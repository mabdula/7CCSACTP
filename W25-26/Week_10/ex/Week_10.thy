(*<*)
theory Week_10
  imports "HOL-Data_Structures.Set_Specs" "HOL-Data_Structures.Map_Specs"
begin
(*>*)

text \<open>\ExerciseSheet{10}{Proving Loops Correct: Invariants and Termination}\<close>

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

lemma invar_well_formed_upd1:
  assumes "DFS_call_1_conds st" "invar_well_formed st"
  shows "invar_well_formed (DFS_upd1 st)"
  sorry

lemma invar_well_formed_upd2:
  "\<lbrakk>DFS_call_2_conds st; invar_well_formed st\<rbrakk> \<Longrightarrow> invar_well_formed (DFS_upd2 st)"
  sorry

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
  sorry

lemma invar_seen_stack_upd2:
  assumes "DFS_call_2_conds st" "invar_seen_stack st"
  shows "invar_seen_stack (DFS_upd2 st)"
  sorry

text \<open>\Exercise{Termination}\<close>

text \<open>
  \paragraph{(a)} Define the two measures of the lecture: \<open>call_1_measure st\<close> is the number of
  vertices of \<open>G\<close> that have not been seen, and \<open>call_2_measure st\<close> is the number of vertices on
  the stack. Their lexicographic combination is well-founded:
\<close>

definition call_1_measure :: "('v, 'vset) DFS_state \<Rightarrow> nat" where
(*<*)
  "call_1_measure st = card (dVs (Graph.digraph_abs G) - t_set (seen st))"
(*>*)

definition call_2_measure :: "('v, 'vset) DFS_state \<Rightarrow> nat" where
(*<*)
  "call_2_measure st = card (set (stack st))"
(*>*)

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
  sorry

lemma call_2_goes_down:
  assumes "DFS_call_2_conds st" "invar_seen_stack st"
  shows "(DFS_upd2 st, st) \<in> DFS_term_rel"
  sorry

text \<open>
  \paragraph{(c)} Prove that DFS terminates on every state that satisfies the two invariants. Use
  well-founded induction on \<open>DFS_term_rel\<close> and \<open>DFS_domintros\<close>, as in the lecture; the step
  lemmas of Exercise 10.1 give the invariants for the next state.
\<close>

lemma DFS_terminates:
  assumes "invar_well_formed st" "invar_seen_stack st"
  shows "DFS_dom st"
  sorry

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
  sorry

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
  sorry

lemma invar_seen_stack_initial: "invar_seen_stack initial_state"
  sorry

text \<open>
  Then prove that DFS terminates on the initial state, and that every vertex that it has seen at
  the end is a vertex of \<open>G\<close>.
\<close>

lemma DFS_initial: "DFS_dom initial_state"
  sorry

lemma seen_DFS_initial: "t_set (seen (DFS initial_state)) \<subseteq> dVs (Graph.digraph_abs G)"
  sorry

end

(*<*)
end
(*>*)
