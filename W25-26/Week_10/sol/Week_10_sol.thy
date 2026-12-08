(*<*)
theory Week_10_sol
  imports "HOL-Data_Structures.Set_Specs" "HOL-Data_Structures.Map_Specs"
begin
(*>*)

text \<open>\ExerciseSheet{10}{Proving Loops Correct: Invariants and Termination (Solutions)}\<close>

text \<open>\paragraph{About these solutions.} Every Isabelle proof method (e.g.\ \<open>rule\<close>, \<open>simp\<close>),
      Isar keyword (e.g.\ \<open>have\<close>, \<open>also\<close>), attribute (e.g.\ \<open>OF\<close>, \<open>of\<close>) and method modifier
      (e.g.\ \<open>arbitrary:\<close>, \<open>simp add:\<close>) is explained in a short comment, marked ---, the first
      time it appears in the solutions, in sheet order from Week 1. Later uses are not explained
      again, so if you meet an unfamiliar construct, look for its first use in an earlier solution.
      Each proof is also labelled with its style; the module's preferred style is declarative (Isar),
      where every step states what it proves.\<close>

text \<open>
  In the lecture we proved properties of depth-first search (DFS): that its loop invariants are
  preserved by every iteration, that DFS terminates, and that an invariant holds for the final
  state. In this sheet we do the same for a variant of DFS \emph{without a target vertex}: it
  explores every vertex that is reachable from the source \<open>s\<close>, and stops when the stack is empty.
  The set \<open>seen\<close> of the final state is then the set of vertices reachable from \<open>s\<close>.
\<close>

text \<open>
  \paragraph{The model.} We use the model of graphs from the lecture and from Sheet 9. The
  mathematical model:
\<close>

definition dVs :: "('v \<times> 'v) set \<Rightarrow> 'v set" where
  "dVs G = \<Union> {{v1, v2} | v1 v2. (v1, v2) \<in> G}"

definition neighbourhood :: "('v \<times> 'v) set \<Rightarrow> 'v \<Rightarrow> 'v set" where
  "neighbourhood G u = {v. (u, v) \<in> G}"

lemma neighbourhood_in_dVs: "v \<in> neighbourhood G u \<Longrightarrow> v \<in> dVs G"
  unfolding neighbourhood_def dVs_def by blast

text \<open>Sets with a choice operator, and the graph ADT:\<close>

locale Set_Choose = Set where set = t_set for t_set :: "'s \<Rightarrow> 'a set" +
  fixes sel :: "'s \<Rightarrow> 'a"
  assumes choose: "s \<noteq> empty \<Longrightarrow> isin s (sel s)"

locale Pair_Graph_Specs =
  adjmap: Map where update = update and invar = adjmap_inv +
  vset: Set_Choose where empty = vset_empty and delete = vset_delete and invar = vset_inv
  for update :: "'v \<Rightarrow> 'vset \<Rightarrow> 'adjmap \<Rightarrow> 'adjmap" and adjmap_inv :: "'adjmap \<Rightarrow> bool"
    and vset_empty :: "'vset" and vset_delete :: "'v \<Rightarrow> 'vset \<Rightarrow> 'vset"
    and vset_inv :: "'vset \<Rightarrow> bool"
begin

notation vset_empty ("\<emptyset>\<^sub>V")

definition neighb :: "'adjmap \<Rightarrow> 'v \<Rightarrow> 'vset" where
  "neighb G v = (case lookup G v of Some vs \<Rightarrow> vs | None \<Rightarrow> \<emptyset>\<^sub>V)"

definition digraph_abs :: "'adjmap \<Rightarrow> ('v \<times> 'v) set" where
  "digraph_abs G = {(u, v). isin (neighb G u) v}"

definition graph_inv :: "'adjmap \<Rightarrow> bool" where
  "graph_inv G = (adjmap_inv G \<and> (\<forall>v vs. lookup G v = Some vs \<longrightarrow> vset_inv vs))"

definition finite_graph :: "'adjmap \<Rightarrow> bool" where
  "finite_graph G = finite {v. lookup G v \<noteq> None}"

definition finite_vsets :: "bool" where
  "finite_vsets = (\<forall>vs. finite (t_set vs))"

text \<open>Facts about these definitions that we need below:\<close>

lemma vset_inv_neighb: "graph_inv G \<Longrightarrow> vset_inv (neighb G u)"
  by (auto simp: graph_inv_def neighb_def vset.invar_empty split: option.split)

lemma neighbourhood_abs: "graph_inv G \<Longrightarrow> t_set (neighb G u) = neighbourhood (digraph_abs G) u"
  using vset_inv_neighb by (auto simp: digraph_abs_def neighbourhood_def vset.set_isin)

lemma nonempty_set: "\<lbrakk>vset_inv vs; vs \<noteq> \<emptyset>\<^sub>V\<rbrakk> \<Longrightarrow> sel vs \<in> t_set vs"
  using vset.choose vset.set_isin by blast

lemma finite_dVs:
  assumes "graph_inv G" "finite_graph G" "finite_vsets"
  shows "finite (dVs (digraph_abs G))"
proof -
  have "digraph_abs G \<subseteq> (SIGMA u : {u. lookup G u \<noteq> None}. t_set (neighb G u))"
    using assms(1) vset.set_isin vset.set_empty vset.invar_empty
    by (fastforce simp: digraph_abs_def neighb_def graph_inv_def split: option.splits)
  moreover have "finite (SIGMA u : {u. lookup G u \<noteq> None}. t_set (neighb G u))"
    using assms(2,3) by (simp add: finite_graph_def finite_vsets_def)
  ultimately have "finite (digraph_abs G)"
    by (rule finite_subset)
  moreover have "dVs (digraph_abs G) \<subseteq> Domain (digraph_abs G) \<union> Range (digraph_abs G)"
    by (auto simp: dVs_def)
  ultimately show ?thesis
    by (meson finite_Domain finite_Range finite_Un finite_subset)
qed

end

text \<open>
  DFS without a target is defined in a locale like the one of the lecture. It fixes the graph \<open>G\<close>
  and the source \<open>s\<close>, but no target. The assumptions \<open>DFS_axioms\<close> are those of the lecture:
  \<open>G\<close> satisfies the graph invariant, the graph and all vertex sets are finite, and \<open>s\<close> is a
  vertex of \<open>G\<close>.
\<close>

locale DFS_reach =
  Graph: Pair_Graph_Specs where lookup = lookup +
  set_ops: Set2 vset_empty vset_delete _ t_set vset_inv insert
  for lookup :: "'adjmap \<Rightarrow> 'v \<Rightarrow> 'vset option" +
  fixes G :: "'adjmap" and s :: "'v"
  assumes DFS_axioms: "Graph.graph_inv G" "Graph.finite_graph G" "Graph.finite_vsets"
                      "s \<in> dVs (Graph.digraph_abs G)"

text \<open>The state has no \<open>return\<close> field, since there is no target to report on:\<close>

record ('v, 'vset) DFS_state =
  stack :: "'v list"
  seen :: "'vset"

context DFS_reach
begin

abbreviation neighb' :: "'v \<Rightarrow> 'vset" ("\<N>\<^sub>G _" 100) where
  "\<N>\<^sub>G v \<equiv> Graph.neighb G v"

notation diff (infixl "-\<^sub>G" 65)

text \<open>
  The algorithm is DFS of the lecture without the case \<open>v = t\<close>: if the top \<open>v\<close> of the stack
  has an unseen neighbour, push one; otherwise pop \<open>v\<close>. When the stack is empty, stop.
\<close>

function (domintros) DFS :: "('v, 'vset) DFS_state \<Rightarrow> ('v, 'vset) DFS_state" where
  "DFS st =
     (case stack st of
        v # stack_tl \<Rightarrow>
          (if \<N>\<^sub>G v -\<^sub>G seen st \<noteq> \<emptyset>\<^sub>V then
             let u = sel (\<N>\<^sub>G v -\<^sub>G seen st)
             in DFS (st\<lparr>stack := u # stack st, seen := insert u (seen st)\<rparr>)
           else DFS (st\<lparr>stack := stack_tl\<rparr>))
      | [] \<Rightarrow> st)"
  by pat_completeness auto

text \<open>
  The execution paths, as in the lecture: two recursive calls and one return, each with a
  condition, and an update for each recursive call.
\<close>

definition DFS_call_1_conds :: "('v, 'vset) DFS_state \<Rightarrow> bool" where
  "DFS_call_1_conds st = (\<exists>v stack_tl. stack st = v # stack_tl \<and> \<N>\<^sub>G v -\<^sub>G seen st \<noteq> \<emptyset>\<^sub>V)"

definition DFS_upd1 :: "('v, 'vset) DFS_state \<Rightarrow> ('v, 'vset) DFS_state" where
  "DFS_upd1 st =
     (let u = sel (\<N>\<^sub>G (hd (stack st)) -\<^sub>G seen st)
      in st\<lparr>stack := u # stack st, seen := insert u (seen st)\<rparr>)"

definition DFS_call_2_conds :: "('v, 'vset) DFS_state \<Rightarrow> bool" where
  "DFS_call_2_conds st = (\<exists>v stack_tl. stack st = v # stack_tl \<and> \<N>\<^sub>G v -\<^sub>G seen st = \<emptyset>\<^sub>V)"

definition DFS_upd2 :: "('v, 'vset) DFS_state \<Rightarrow> ('v, 'vset) DFS_state" where
  "DFS_upd2 st = st\<lparr>stack := tl (stack st)\<rparr>"

definition DFS_ret_1_conds :: "('v, 'vset) DFS_state \<Rightarrow> bool" where
  "DFS_ret_1_conds st = (stack st = [])"

text \<open>
  The lemmas of the lecture about the execution paths, for this DFS. Every state takes one of the
  three paths; the rewrite rules for terminating states; the induction principle; and the rule to
  prove termination:
\<close>

lemma DFS_cases:
  assumes "DFS_call_1_conds st \<Longrightarrow> P" "DFS_call_2_conds st \<Longrightarrow> P" "DFS_ret_1_conds st \<Longrightarrow> P"
  shows "P"
  using assms by (cases "stack st") (auto simp: DFS_call_1_conds_def DFS_call_2_conds_def DFS_ret_1_conds_def)

lemma DFS_simps:
  assumes "DFS_dom st"
  shows "DFS_call_1_conds st \<Longrightarrow> DFS st = DFS (DFS_upd1 st)"
        "DFS_call_2_conds st \<Longrightarrow> DFS st = DFS (DFS_upd2 st)"
        "DFS_ret_1_conds st \<Longrightarrow> DFS st = st"
  by (auto simp: DFS.psimps[OF assms] Let_def DFS_call_1_conds_def DFS_upd1_def
                 DFS_call_2_conds_def DFS_upd2_def DFS_ret_1_conds_def)

lemma DFS_induct:
  assumes "DFS_dom st"
  assumes "\<And>st. \<lbrakk>DFS_dom st;
                  DFS_call_1_conds st \<Longrightarrow> P (DFS_upd1 st);
                  DFS_call_2_conds st \<Longrightarrow> P (DFS_upd2 st)\<rbrakk> \<Longrightarrow> P st"
  shows "P st"
  apply (rule DFS.pinduct[OF assms(1)])
  apply (rule assms(2)[simplified DFS_call_1_conds_def DFS_upd1_def DFS_call_2_conds_def DFS_upd2_def])
  by (auto simp: Let_def split: list.splits)

lemma DFS_domintros:
  assumes "DFS_call_1_conds st \<Longrightarrow> DFS_dom (DFS_upd1 st)"
  assumes "DFS_call_2_conds st \<Longrightarrow> DFS_dom (DFS_upd2 st)"
  shows "DFS_dom st"
proof (rule DFS.domintros, goal_cases)
  case (1 v stack_tl)
  then show ?case
    using assms(1) by (force simp: DFS_call_1_conds_def DFS_upd1_def Let_def)
next
  case (2 v stack_tl)
  then show ?case
    using assms(2) by (force simp: DFS_call_2_conds_def DFS_upd2_def)
qed

text \<open>\Exercise{Loop Invariants}\<close>

text \<open>
  We use the two invariants of the lecture that the termination proof needs: \<open>seen\<close> satisfies
  the set invariant; and the stack has no duplicates, everything on it has been seen, and
  everything seen is a vertex of \<open>G\<close>.
\<close>

definition invar_well_formed :: "('v, 'vset) DFS_state \<Rightarrow> bool" where
  "invar_well_formed st = vset_inv (seen st)"

definition invar_seen_stack :: "('v, 'vset) DFS_state \<Rightarrow> bool" where
  "invar_seen_stack st =
     (distinct (stack st) \<and> set (stack st) \<subseteq> t_set (seen st)
      \<and> t_set (seen st) \<subseteq> dVs (Graph.digraph_abs G))"

text \<open>
  \paragraph{Hints:} \<open>Graph.vset.set_insert\<close> and \<open>Graph.vset.invar_insert\<close> are the
  specifications of \<open>insert\<close>. \<open>neighbourhood_in_dVs\<close>: a neighbour is a vertex of the graph.

  \paragraph{(a)} Prove the step lemmas for \<open>invar_well_formed\<close>: both recursive paths preserve it.
\<close>

lemma DFS_upd1_new:
  assumes "DFS_call_1_conds st" "vset_inv (seen st)"
  obtains v stack_tl u where "stack st = v # stack_tl"
    "DFS_upd1 st = st\<lparr>stack := u # stack st, seen := insert u (seen st)\<rparr>"
    "u \<in> neighbourhood (Graph.digraph_abs G) v" "u \<notin> t_set (seen st)"
proof -
  obtain v stack_tl where v: "stack st = v # stack_tl" "\<N>\<^sub>G v -\<^sub>G seen st \<noteq> \<emptyset>\<^sub>V"
    using assms(1) by (auto simp: DFS_call_1_conds_def)
  let ?u = "sel (\<N>\<^sub>G v -\<^sub>G seen st)"
  have inv: "vset_inv (\<N>\<^sub>G v)"
    using DFS_axioms(1) by (rule Graph.vset_inv_neighb)
  then have "?u \<in> t_set (\<N>\<^sub>G v -\<^sub>G seen st)"
    using assms(2) v(2) by (simp add: Graph.nonempty_set set_ops.invar_diff)
  then have "?u \<in> neighbourhood (Graph.digraph_abs G) v" "?u \<notin> t_set (seen st)"
    using inv assms(2) DFS_axioms(1) by (auto simp: set_ops.set_diff Graph.neighbourhood_abs)
  moreover have "DFS_upd1 st = st\<lparr>stack := ?u # stack st, seen := insert ?u (seen st)\<rparr>"
    using v(1) by (simp add: DFS_upd1_def Let_def)
  ultimately show ?thesis
    using v(1) that by blast
qed
  \<comment> \<open>A helper lemma for call 1 (see the hint of (b)), which we use in (a), in (b) and in
     Exercise 10.2(b): it names the top \<open>v\<close> of the stack and the pushed vertex \<open>u\<close>, and says
     that \<open>u\<close> is an unseen neighbour of \<open>v\<close>.
     \<^theory_text>\<open>obtains\<close> (new) states the lemma as a way to obtain \<open>v\<close>, \<open>stack_tl\<close> and \<open>u\<close> with these
     properties; its proof ends by applying \<open>that\<close>, the rule that the \<^theory_text>\<open>obtains\<close> clause stands for.\<close>
  \<comment> \<open>Style: declarative (Isar): the element picked by \<open>sel\<close>, then its two properties via the
     specifications of set difference and of the neighbourhood.\<close>

lemma invar_well_formed_upd1:
  assumes "DFS_call_1_conds st" "invar_well_formed st"
  shows "invar_well_formed (DFS_upd1 st)"
proof -
  have inv: "vset_inv (seen st)"
    using assms(2) by (simp add: invar_well_formed_def)
  obtain v stack_tl u where v: "stack st = v # stack_tl"
      and upd: "DFS_upd1 st = st\<lparr>stack := u # stack st, seen := insert u (seen st)\<rparr>"
      and u: "u \<in> neighbourhood (Graph.digraph_abs G) v" "u \<notin> t_set (seen st)"
    using assms(1) inv by (rule DFS_upd1_new)
  have "vset_inv (insert u (seen st))"
    using inv by (rule Graph.vset.invar_insert)
  then show ?thesis
    using upd by (simp add: invar_well_formed_def)
qed
  \<comment> \<open>Call 1 inserts \<open>u\<close> into \<open>seen\<close>, and \<open>insert\<close> preserves the set invariant.\<close>
  \<comment> \<open>Style: declarative (Isar): the new state from the helper lemma, then the invariant for its
     \<open>seen\<close>.\<close>

lemma invar_well_formed_upd2:
  "\<lbrakk>DFS_call_2_conds st; invar_well_formed st\<rbrakk> \<Longrightarrow> invar_well_formed (DFS_upd2 st)"
  by (simp add: invar_well_formed_def DFS_upd2_def)
  \<comment> \<open>Style: procedural one-liner: call 2 does not change \<open>seen\<close>.\<close>

text \<open>
  \paragraph{(b)} Prove the step lemmas for \<open>invar_seen_stack\<close>. For call 1, first show that the
  vertex \<open>u\<close> that it pushes is a neighbour of the top \<open>v\<close> of the stack that has not been seen.
  This needs \<open>invar_well_formed\<close>: it lets you use the specifications of the set operations.

  \paragraph{Hints:} \<open>Graph.nonempty_set\<close>: \<open>sel\<close> picks an element of a non-empty set.
  \<open>set_ops.set_diff\<close> and \<open>set_ops.invar_diff\<close>: the specification of \<open>-\<^sub>G\<close>.
  \<open>Graph.vset_inv_neighb\<close> and \<open>Graph.neighbourhood_abs\<close>: neighbourhoods satisfy the set invariant,
  and \<open>\<N>\<^sub>G v\<close> is the neighbourhood of \<open>v\<close> in \<open>G\<close>.
\<close>

lemma invar_seen_stack_upd1:
  assumes "DFS_call_1_conds st" "invar_well_formed st" "invar_seen_stack st"
  shows "invar_seen_stack (DFS_upd1 st)"
proof -
  have inv: "vset_inv (seen st)"
    using assms(2) by (simp add: invar_well_formed_def)
  obtain v stack_tl u where v: "stack st = v # stack_tl"
      and upd: "DFS_upd1 st = st\<lparr>stack := u # stack st, seen := insert u (seen st)\<rparr>"
      and u: "u \<in> neighbourhood (Graph.digraph_abs G) v" "u \<notin> t_set (seen st)"
    using assms(1) inv by (rule DFS_upd1_new)
  have seen': "t_set (seen (DFS_upd1 st)) = Set.insert u (t_set (seen st))"
    using upd inv by (simp add: Graph.vset.set_insert)
  have old: "distinct (stack st)" "set (stack st) \<subseteq> t_set (seen st)"
            "t_set (seen st) \<subseteq> dVs (Graph.digraph_abs G)"
    using assms(3) by (auto simp: invar_seen_stack_def)
  have "distinct (stack (DFS_upd1 st))"
    using upd old(1,2) u(2) by auto
  moreover have "set (stack (DFS_upd1 st)) \<subseteq> t_set (seen (DFS_upd1 st))"
    using upd seen' old(2) by auto
  moreover have "t_set (seen (DFS_upd1 st)) \<subseteq> dVs (Graph.digraph_abs G)"
    using seen' old(3) u(1) neighbourhood_in_dVs by auto
  ultimately show ?thesis
    by (simp add: invar_seen_stack_def)
qed
  \<comment> \<open>The three parts of the invariant, one at a time: \<open>u\<close> was not seen, so it is not on the
     stack; \<open>u\<close> is now seen; and \<open>u\<close> is a neighbour, hence a vertex, of \<open>G\<close>.\<close>
  \<comment> \<open>Style: declarative (Isar): the facts about the new state first, then one step per part of
     the invariant.\<close>

lemma invar_seen_stack_upd2:
  assumes "DFS_call_2_conds st" "invar_seen_stack st"
  shows "invar_seen_stack (DFS_upd2 st)"
proof -
  obtain v stack_tl where v: "stack st = v # stack_tl"
    using assms(1) by (auto simp: DFS_call_2_conds_def)
  then show ?thesis
    using assms(2) by (auto simp: invar_seen_stack_def DFS_upd2_def)
qed
  \<comment> \<open>Call 2 pops the top of the stack and leaves \<open>seen\<close> unchanged: a sublist of a distinct list
     is distinct, and its elements are among the old ones.\<close>
  \<comment> \<open>Style: declarative (Isar) skeleton: name the top of the stack, then \<open>auto\<close>.\<close>

text \<open>\Exercise{Termination}\<close>

text \<open>
  \paragraph{(a)} Define the two measures of the lecture: \<open>call_1_measure st\<close> is the number of
  vertices of \<open>G\<close> that have not been seen, and \<open>call_2_measure st\<close> is the number of vertices on
  the stack. Their lexicographic combination is well-founded:
\<close>

definition call_1_measure :: "('v, 'vset) DFS_state \<Rightarrow> nat" where
  "call_1_measure st = card (dVs (Graph.digraph_abs G) - t_set (seen st))"

definition call_2_measure :: "('v, 'vset) DFS_state \<Rightarrow> nat" where
  "call_2_measure st = card (set (stack st))"

definition DFS_term_rel :: "(('v, 'vset) DFS_state \<times> ('v, 'vset) DFS_state) set" where
  "DFS_term_rel = call_1_measure <*mlex*> call_2_measure <*mlex*> {}"

lemma wf_DFS_term_rel: "wf DFS_term_rel"
  by (simp add: DFS_term_rel_def wf_mlex)

text \<open>
  \paragraph{(b)} Prove that both recursive calls go down in \<open>DFS_term_rel\<close>, for states that
  satisfy the two invariants.

  \paragraph{Hints:} \<open>mlex_less\<close>: if \<open>f x < f y\<close>, then \<open>(x, y) \<in> f <*mlex*> R\<close>. \<open>mlex_leq\<close>: if
  \<open>f x \<le> f y\<close> and \<open>(x, y) \<in> R\<close>, then \<open>(x, y) \<in> f <*mlex*> R\<close>. \<open>psubset_card_mono\<close>: a proper
  subset of a finite set has smaller cardinality. \<open>Graph.finite_dVs\<close>: \<open>G\<close> has finitely many
  vertices.
\<close>

lemma call_1_goes_down:
  assumes "DFS_call_1_conds st" "invar_well_formed st" "invar_seen_stack st"
  shows "(DFS_upd1 st, st) \<in> DFS_term_rel"
proof -
  have inv: "vset_inv (seen st)"
    using assms(2) by (simp add: invar_well_formed_def)
  obtain v stack_tl u where upd: "DFS_upd1 st = st\<lparr>stack := u # stack st, seen := insert u (seen st)\<rparr>"
      and u: "u \<in> neighbourhood (Graph.digraph_abs G) v" "u \<notin> t_set (seen st)"
    using assms(1) inv by (rule DFS_upd1_new)
  have "u \<in> dVs (Graph.digraph_abs G)"
    using u(1) by (rule neighbourhood_in_dVs)
  then have "dVs (Graph.digraph_abs G) - t_set (seen (DFS_upd1 st))
               \<subset> dVs (Graph.digraph_abs G) - t_set (seen st)"
    using upd inv u(2) by (auto simp: Graph.vset.set_insert)
  moreover have "finite (dVs (Graph.digraph_abs G))"
    using DFS_axioms(1-3) by (rule Graph.finite_dVs)
  ultimately have "call_1_measure (DFS_upd1 st) < call_1_measure st"
    by (simp add: call_1_measure_def psubset_card_mono)
  then show ?thesis
    by (simp add: DFS_term_rel_def mlex_less)
qed
  \<comment> \<open>Call 1 adds the vertex \<open>u\<close> of \<open>G\<close> to \<open>seen\<close>, and \<open>u\<close> was not seen before: one vertex
     less is unseen.\<close>
  \<comment> \<open>Style: declarative (Isar): the new vertex, then the proper subset, then the measure.\<close>

lemma call_2_goes_down:
  assumes "DFS_call_2_conds st" "invar_seen_stack st"
  shows "(DFS_upd2 st, st) \<in> DFS_term_rel"
proof -
  obtain v stack_tl where v: "stack st = v # stack_tl"
    using assms(1) by (auto simp: DFS_call_2_conds_def)
  have "v \<notin> set stack_tl"
    using v assms(2) by (simp add: invar_seen_stack_def)
  then have "set (stack (DFS_upd2 st)) \<subset> set (stack st)"
    using v by (auto simp: DFS_upd2_def)
  then have "call_2_measure (DFS_upd2 st) < call_2_measure st"
    by (simp add: call_2_measure_def psubset_card_mono)
  moreover have "call_1_measure (DFS_upd2 st) = call_1_measure st"
    by (simp add: call_1_measure_def DFS_upd2_def)
  ultimately show ?thesis
    by (simp add: DFS_term_rel_def mlex_leq mlex_less)
qed
  \<comment> \<open>Call 2 leaves \<open>seen\<close> unchanged, so the first measure stays the same. The stack is distinct,
     so popping \<open>v\<close> removes it from the set of vertices on the stack.\<close>
  \<comment> \<open>Style: declarative (Isar): the popped vertex is not on the rest of the stack, so the second
     measure drops, and the first stays the same.\<close>

text \<open>
  \paragraph{(c)} Prove that DFS terminates on every state that satisfies the two invariants. Use
  well-founded induction on \<open>DFS_term_rel\<close> and \<open>DFS_domintros\<close>, as in the lecture; the step
  lemmas of Exercise 10.1 give the invariants for the next state.
\<close>

lemma DFS_terminates:
  assumes "invar_well_formed st" "invar_seen_stack st"
  shows "DFS_dom st"
  using wf_DFS_term_rel assms
proof (induction rule: wf_induct_rule)
  case (less st)
  show ?case
  proof (rule DFS_domintros)
    assume c: "DFS_call_1_conds st"
    have "(DFS_upd1 st, st) \<in> DFS_term_rel"
      using c less.prems by (rule call_1_goes_down)
    moreover have "invar_well_formed (DFS_upd1 st)" "invar_seen_stack (DFS_upd1 st)"
      using c less.prems by (auto intro: invar_well_formed_upd1 invar_seen_stack_upd1)
    ultimately show "DFS_dom (DFS_upd1 st)"
      by (rule less.IH)
  next
    assume c: "DFS_call_2_conds st"
    have "(DFS_upd2 st, st) \<in> DFS_term_rel"
      using c less.prems(2) by (rule call_2_goes_down)
    moreover have "invar_well_formed (DFS_upd2 st)" "invar_seen_stack (DFS_upd2 st)"
      using c less.prems by (auto intro: invar_well_formed_upd2 invar_seen_stack_upd2)
    ultimately show "DFS_dom (DFS_upd2 st)"
      by (rule less.IH)
  qed
qed
  \<comment> \<open>\<open>wf_induct_rule\<close> is well-founded induction: to prove a property of \<open>st\<close>, we may assume it
     for every state below \<open>st\<close> in the well-founded relation (\<open>less.IH\<close>). The first fact after
     \<^theory_text>\<open>using\<close> is the well-foundedness of the relation. \<^theory_text>\<open>proof (rule DFS_domintros)\<close> leaves one
     goal per recursive path.\<close>
  \<comment> \<open>Style: declarative (Isar), as in the lecture: for each recursive path, the next state is
     below \<open>st\<close> and satisfies the invariants, so DFS terminates on it by the induction hypothesis.\<close>

text \<open>\Exercise{The Invariants Hold for the Final State}\<close>

text \<open>
  \paragraph{(a)} Prove that, if DFS terminates on a state that satisfies both invariants, then
  they also hold for the final state \<open>DFS st\<close>. Follow the proof of the lecture: use
  \<open>DFS_induct\<close> with \<open>P st = (I st \<longrightarrow> I (DFS st))\<close>, where \<open>I\<close> is the conjunction of the two invariants, and
  consider the three paths with \<open>DFS_cases\<close>. You get the induction principle for this \<open>P\<close> with
  \<^theory_text>\<open>using assms(2,3) proof (induction rule: DFS_induct[OF assms(1)])\<close>. Continue with
  \<^theory_text>\<open>case IH: (1 st)\<close>: then \<open>IH(1)\<close> is \<open>DFS_dom st\<close>, \<open>IH(2)\<close> and \<open>IH(3)\<close> are the induction
  hypotheses for the two recursive paths, and \<open>IH(4)\<close>, \<open>IH(5)\<close> are the invariants of \<open>st\<close>.
\<close>

lemma invars_DFS:
  assumes "DFS_dom st" "invar_well_formed st" "invar_seen_stack st"
  shows "invar_well_formed (DFS st) \<and> invar_seen_stack (DFS st)"
  using assms(2,3)
proof (induction rule: DFS_induct[OF assms(1)])
  case IH: (1 st)
  show ?case
  proof (rule DFS_cases[of st])
    assume c: "DFS_call_1_conds st"
    have "invar_well_formed (DFS_upd1 st)" "invar_seen_stack (DFS_upd1 st)"
      using c IH(4,5) by (auto intro: invar_well_formed_upd1 invar_seen_stack_upd1)
    then have "invar_well_formed (DFS (DFS_upd1 st)) \<and> invar_seen_stack (DFS (DFS_upd1 st))"
      by (rule IH(2)[OF c])
    moreover have "DFS st = DFS (DFS_upd1 st)"
      using IH(1) c by (rule DFS_simps(1))
    ultimately show ?thesis
      by simp
  next
    assume c: "DFS_call_2_conds st"
    have "invar_well_formed (DFS_upd2 st)" "invar_seen_stack (DFS_upd2 st)"
      using c IH(4,5) by (auto intro: invar_well_formed_upd2 invar_seen_stack_upd2)
    then have "invar_well_formed (DFS (DFS_upd2 st)) \<and> invar_seen_stack (DFS (DFS_upd2 st))"
      by (rule IH(3)[OF c])
    moreover have "DFS st = DFS (DFS_upd2 st)"
      using IH(1) c by (rule DFS_simps(2))
    ultimately show ?thesis
      by simp
  next
    assume r: "DFS_ret_1_conds st"
    have "DFS st = st"
      using IH(1) r by (rule DFS_simps(3))
    then show ?thesis
      using IH(4,5) by simp
  qed
qed
  \<comment> \<open>\<^theory_text>\<open>DFS_induct[OF assms(1)]\<close> is the induction rule of the lecture, for the state \<open>st\<close> of the
     lemma. \<^theory_text>\<open>case IH: (1 st)\<close> (new) names the facts of the induction step \<open>IH\<close>.
     \<^theory_text>\<open>proof (rule DFS_cases[of st])\<close> splits the proof into the three paths.\<close>
  \<comment> \<open>Style: declarative (Isar), following the proof of the lecture: in each recursive case, the
     step lemmas give the invariants for the next state, the induction hypothesis gives them for
     the final state, and \<open>DFS_simps\<close> says that this is also the final state of \<open>st\<close>.\<close>

text \<open>
  \paragraph{(b)} Put everything together. DFS starts with only the source \<open>s\<close> on the stack and
  in \<open>seen\<close>:
\<close>

definition initial_state :: "('v, 'vset) DFS_state" where
  "initial_state = \<lparr>stack = [s], seen = insert s \<emptyset>\<^sub>V\<rparr>"

text \<open>
  First prove that both invariants hold for the initial state.

  \paragraph{Hints:} \<open>Graph.vset.set_empty\<close> and \<open>Graph.vset.invar_empty\<close> are the
  specifications of \<open>\<emptyset>\<^sub>V\<close>.
\<close>

lemma invar_well_formed_initial: "invar_well_formed initial_state"
  by (simp add: invar_well_formed_def initial_state_def Graph.vset.invar_insert Graph.vset.invar_empty)
  \<comment> \<open>Style: procedural one-liner: \<open>simp\<close> with the definitions and the specification of the
     Set ADT.\<close>

lemma invar_seen_stack_initial: "invar_seen_stack initial_state"
  using DFS_axioms(4)
  by (simp add: invar_seen_stack_def initial_state_def Graph.vset.set_insert Graph.vset.set_empty
                Graph.vset.invar_empty)
  \<comment> \<open>Style: procedural one-liner: the only seen vertex is \<open>s\<close>, which is a vertex of \<open>G\<close> by
     \<open>DFS_axioms\<close>.\<close>

text \<open>
  Then prove that DFS terminates on the initial state, and that every vertex that it has seen at
  the end is a vertex of \<open>G\<close>.
\<close>

lemma DFS_initial: "DFS_dom initial_state"
  using invar_well_formed_initial invar_seen_stack_initial by (rule DFS_terminates)

lemma seen_DFS_initial: "t_set (seen (DFS initial_state)) \<subseteq> dVs (Graph.digraph_abs G)"
proof -
  have "invar_seen_stack (DFS initial_state)"
    using invars_DFS[OF DFS_initial invar_well_formed_initial invar_seen_stack_initial] by simp
  then show ?thesis
    by (simp add: invar_seen_stack_def)
qed
  \<comment> \<open>Termination (Exercise 10.2(c)) gives \<open>DFS_dom initial_state\<close>; with the invariants of
     the initial state, Exercise 10.3(a) gives the invariants for the final state.\<close>
  \<comment> \<open>Style: declarative (Isar): the invariant for the final state, then its last part.\<close>

end

(*<*)
end
(*>*)
