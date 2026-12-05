(*<*)
theory Week_9_sol
  imports "HOL-Data_Structures.Tree23_Map"
begin
(*>*)

text \<open>\ExerciseSheet{9}{Graph Algorithms: Modelling Depth-First Search (Solutions)}\<close>

text \<open>\paragraph{About these solutions.} Every Isabelle proof method (e.g.\ \<open>rule\<close>, \<open>simp\<close>),
      Isar keyword (e.g.\ \<open>have\<close>, \<open>also\<close>), attribute (e.g.\ \<open>OF\<close>, \<open>of\<close>) and method modifier
      (e.g.\ \<open>arbitrary:\<close>, \<open>simp add:\<close>) is explained in a short comment, marked ---, the first
      time it appears in the solutions, in sheet order from Week 1. Later uses are not explained
      again, so if you meet an unfamiliar construct, look for its first use in an earlier solution.
      Each proof is also labelled with its style; the module's preferred style is declarative (Isar),
      where every step states what it proves.\<close>

text \<open>
  In the lecture we modelled depth-first search (DFS) on top of abstract data types. In this sheet
  we do the same for \emph{breadth-first search} (BFS), implement the graph ADT with 2-3
  trees, and run BFS on the example graph of the lecture.
\<close>

text \<open>\Exercise{Breadth-First Search on Paper}\<close>

text \<open>
  BFS explores a graph in layers. Starting from a source vertex \<open>s\<close>, it first visits \<open>s\<close>, then all
  neighbours of \<open>s\<close>, then all their neighbours that have not been visited yet, and so on. The set
  of vertices of the current layer is called the \emph{frontier}. In pseudocode:
  \begin{center}
  \begin{tabular}{l}
  $\mathit{visited} := \emptyset$\\
  $\mathit{current} := \{s\}$\\
  \textbf{while} $\mathit{current} \neq \emptyset$ \textbf{do}\\
  \quad $\mathit{visited} := \mathit{visited} \cup \mathit{current}$\\
  \quad $\mathit{current} := \big(\bigcup_{u \in \mathit{current}} N(u)\big) - \mathit{visited}$\\
  \textbf{od}\\
  \textbf{return} $\mathit{visited}$
  \end{tabular}
  \end{center}
  Here $N(u)$ is the neighbourhood of \<open>u\<close>. When the loop stops, \<open>visited\<close> is the set of vertices
  reachable from \<open>s\<close>. We use the graph \<open>G\<close> of the lecture:
  \begin{center}
  \begin{tikzpicture}[scale=0.9,
      vertex/.style={circle,draw=black!50,minimum size=18pt,inner sep=0pt},
      edge/.style={draw,thick,->,>=stealth}]
    \foreach \pos/\name in {{(0,0)/a}, {(2,1)/b}, {(2,-1)/c}, {(4,0.5)/d}, {(5,-1)/e}}
      \node[vertex] (\name) at \pos {$\name$};
    \foreach \source/\dest in {a/b, a/c, b/d, c/e, d/c, d/e}
      \path[edge] (\source) -- (\dest);
    \foreach \source/\dest in {b/c, c/b, c/d}
      \path[edge] (\source) edge [bend right] (\dest);
  \end{tikzpicture}
  \end{center}

  Run BFS on \<open>G\<close> from \<open>s = a\<close>. Give \<open>visited\<close> and \<open>current\<close> before the loop and after each
  iteration.
\<close>

text \<open>
  \paragraph{Solution.}
  \begin{center}
  \begin{tabular}{lll}
  & \<open>visited\<close> & \<open>current\<close>\\\hline
  before the loop & $\emptyset$ & $\{a\}$\\
  after iteration 1 & $\{a\}$ & $\{b, c\}$\\
  after iteration 2 & $\{a, b, c\}$ & $\{d, e\}$\\
  after iteration 3 & $\{a, b, c, d, e\}$ & $\emptyset$
  \end{tabular}
  \end{center}
  In iteration 2, $N(b) \cup N(c) = \{b, c, d, e\}$, and removing the visited vertices leaves
  $\{d, e\}$. In iteration 3, $N(d) \cup N(e) = \{c, e\}$ has only visited vertices, so the new
  frontier is empty and the loop stops. All vertices are reachable from $a$.
\<close>

text \<open>\Exercise{Modelling BFS in Isabelle}\<close>

text \<open>
  We model BFS as in the lecture. First the definitions we need from the lecture. The mathematical
  model of graphs:
\<close>

definition dVs :: "('v \<times> 'v) set \<Rightarrow> 'v set" where
  "dVs G = \<Union> {{v1, v2} | v1 v2. (v1, v2) \<in> G}"

definition neighbourhood :: "('v \<times> 'v) set \<Rightarrow> 'v \<Rightarrow> 'v set" where
  "neighbourhood G u = {v. (u, v) \<in> G}"

text \<open>
  For the ADTs we use the locales \<^locale>\<open>Set\<close>, \<^locale>\<open>Set2\<close> and \<^locale>\<open>Map\<close> of the
  library \<open>HOL-Data_Structures\<close>, where the lecture's ADTs come from. They also have an operation
  \<open>delete\<close>, which we do not use. Sets with a choice operator, and the graph ADT, with its
  abstraction function and invariant:
\<close>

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

definition add_edge :: "'adjmap \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'adjmap" where
  "add_edge G u v = (case lookup G u of
                       Some vs \<Rightarrow> update u (insert v vs) G
                     | None \<Rightarrow> update u (insert v \<emptyset>\<^sub>V) G)"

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

lemma graph_inv_empty: "graph_inv empty"
  by (simp add: graph_inv_def adjmap.invar_empty adjmap.map_empty)

lemma graph_inv_add_edge: "graph_inv G \<Longrightarrow> graph_inv (add_edge G u v)"
  by (auto simp: graph_inv_def add_edge_def adjmap.invar_update adjmap.map_update
                 vset.invar_insert vset.invar_empty split: option.split)

lemma finite_graph_empty: "finite_graph empty"
  by (simp add: finite_graph_def adjmap.map_empty)

lemma finite_graph_add_edge:
  assumes "graph_inv G" "finite_graph G"
  shows "finite_graph (add_edge G u v)"
proof -
  have "{x. lookup (add_edge G u v) x \<noteq> None} = Set.insert u {x. lookup G x \<noteq> None}"
    using assms(1)
    by (auto simp: add_edge_def graph_inv_def adjmap.map_update split: option.split)
  then show ?thesis
    using assms(2) by (simp add: finite_graph_def)
qed

end

text \<open>
  BFS is defined in a locale that combines the graph ADT with the binary set operations, as DFS
  in the lecture. It fixes the graph \<open>G\<close> and the source \<open>s\<close>.

  To compute the next frontier, BFS needs the union of the neighbourhoods of all vertices of the
  current frontier. The Set ADT cannot iterate over the elements of a set, so we cannot define
  this function from the interface. Instead, the locale fixes a function \<open>next_frontier\<close> and
  assumes its specification: \<open>next_frontier f vis\<close> is the set of neighbours of the vertices of
  \<open>f\<close> that are not in \<open>vis\<close>. The last assumptions, \<open>BFS_assms\<close>, say that \<open>G\<close> satisfies the graph
  invariant and that the graph and all sets are finite.
\<close>

locale BFS =
  Graph: Pair_Graph_Specs where lookup = lookup +
  set_ops: Set2 vset_empty vset_delete _ t_set vset_inv insert
  for lookup :: "'adjmap \<Rightarrow> 'v \<Rightarrow> 'vset option" +
  fixes G :: "'adjmap" and s :: "'v"
  fixes next_frontier :: "'vset \<Rightarrow> 'vset \<Rightarrow> 'vset"
  assumes invar_next_frontier:
    "\<lbrakk>vset_inv f; vset_inv vis\<rbrakk> \<Longrightarrow> vset_inv (next_frontier f vis)"
  assumes set_next_frontier:
    "\<lbrakk>vset_inv f; vset_inv vis\<rbrakk> \<Longrightarrow>
       t_set (next_frontier f vis) = (\<Union>u \<in> t_set f. neighbourhood (Graph.digraph_abs G) u) - t_set vis"
  assumes BFS_assms: "Graph.graph_inv G" "Graph.finite_graph G" "Graph.finite_vsets"

text \<open>The state of BFS consists of the two variables of the pseudocode:\<close>

record ('v, 'vset) BFS_state =
  visited :: "'vset"
  current :: "'vset"

context BFS
begin

text \<open>
  \paragraph{(a)} Define BFS, following the pseudocode, as a recursive function on states that
  models the while loop. Use \<^theory_text>\<open>function (domintros)\<close>, as for DFS, and \<open>union\<close> for the union of
  vertex sets.
\<close>

function (domintros) BFS :: "('v, 'vset) BFS_state \<Rightarrow> ('v, 'vset) BFS_state" where
  "BFS st =
     (if current st \<noteq> \<emptyset>\<^sub>V then
        let visited' = union (visited st) (current st);
            current' = next_frontier (current st) visited'
        in BFS (st\<lparr>visited := visited', current := current'\<rparr>)
      else st)"
  by pat_completeness auto
  \<comment> \<open>\<^theory_text>\<open>function\<close> accepts a recursive definition without a termination proof. Its proof
     obligations say that the equations cover all arguments (\<open>pat_completeness\<close>) and do not
     contradict each other (\<open>auto\<close>). \<open>st\<lparr>visited := v\<rparr>\<close> (new) is the record \<open>st\<close> with the field
     \<open>visited\<close> set to \<open>v\<close>.\<close>

text \<open>\paragraph{(b)} Define the initial state: nothing visited, and \<open>s\<close> in the frontier.\<close>

definition initial_state :: "('v, 'vset) BFS_state" where
  "initial_state = \<lparr>visited = \<emptyset>\<^sub>V, current = insert s \<emptyset>\<^sub>V\<rparr>"

text \<open>
  \paragraph{(c)} Since we have not proved that \<open>BFS\<close> terminates, Isabelle cannot execute it.
  To run BFS on examples, define a copy \<open>BFS_exec\<close> of \<open>BFS\<close> with the same body, using
  \<^theory_text>\<open>partial_function (tailrec)\<close> instead of \<^theory_text>\<open>function (domintros)\<close>.
\<close>

partial_function (tailrec) BFS_exec :: "('v, 'vset) BFS_state \<Rightarrow> ('v, 'vset) BFS_state" where
  "BFS_exec st =
     (if current st \<noteq> \<emptyset>\<^sub>V then
        let visited' = union (visited st) (current st);
            current' = next_frontier (current st) visited'
        in BFS_exec (st\<lparr>visited := visited', current := current'\<rparr>)
      else st)"
  \<comment> \<open>\<^theory_text>\<open>partial_function (tailrec)\<close> (new) accepts a recursive definition whose recursive
     call is the last thing the function does (a \emph{tail call}). It needs no termination proof,
     and Isabelle can execute it: for an argument on which it does not terminate, the execution
     simply runs forever.\<close>

end

text \<open>\Exercise{Implementing the Graph ADT and Running BFS}\<close>

text \<open>
  We implement vertex sets with the 2-3 trees of Week 7, as defined in \<open>HOL-Data_Structures\<close>:
  \<open>'v tree23\<close>, with \<open>Tree23_Set.empty\<close> (which is \<open>Leaf\<close>), \<open>Tree23_Set.insert\<close>,
  \<open>Tree23_Set.delete\<close> and \<open>Tree23_Set.isin\<close>. The library proves that they implement the
  \<^locale>\<open>Set\<close> ADT, with the abstraction function \<open>S.set\<close>, the set of the elements of a tree,
  and the invariant \<open>S.invar\<close>: the tree is complete and its elements are sorted. We implement
  the adjacency map with 2-3 trees too: \<open>('v \<times> 'v tree23) tree23\<close>, with \<open>Tree23_Map.update\<close>,
  \<open>Tree23_Map.delete\<close> and \<open>Tree23_Map.lookup\<close>, which implement the \<^locale>\<open>Map\<close> ADT with
  the invariant \<open>M.invar\<close>.

  BFS also needs the union, intersection and difference of vertex sets, which the library does not
  provide for 2-3 trees. We define them by going through the elements of a tree in order, with
  \<open>fold\<close> over the list \<open>inorder t\<close>, inserting or deleting them one at a time, and prove that
  they implement the \<^locale>\<open>Set2\<close> ADT:
\<close>

definition union23 :: "'a::linorder tree23 \<Rightarrow> 'a tree23 \<Rightarrow> 'a tree23" where
  "union23 t1 t2 = fold Tree23_Set.insert (inorder t1) t2"

definition inter23 :: "'a::linorder tree23 \<Rightarrow> 'a tree23 \<Rightarrow> 'a tree23" where
  "inter23 t1 t2 =
     fold (\<lambda>x t. if Tree23_Set.isin t2 x then Tree23_Set.insert x t else t) (inorder t1)
       Tree23_Set.empty"

definition diff23 :: "'a::linorder tree23 \<Rightarrow> 'a tree23 \<Rightarrow> 'a tree23" where
  "diff23 t1 t2 = fold Tree23_Set.delete (inorder t2) t1"

lemma set_inorder23: "set (inorder t) = S.set t"
  by (simp add: S.set_def)

lemma fold_insert23:
  "S.invar t \<Longrightarrow>
     S.invar (fold Tree23_Set.insert xs t) \<and> S.set (fold Tree23_Set.insert xs t) = set xs \<union> S.set t"
  by (induction xs arbitrary: t) (auto simp: S.invar_insert S.set_insert)

lemma fold_delete23:
  "S.invar t \<Longrightarrow>
     S.invar (fold Tree23_Set.delete xs t) \<and> S.set (fold Tree23_Set.delete xs t) = S.set t - set xs"
  by (induction xs arbitrary: t) (auto simp: S.invar_delete S.set_delete)

lemma fold_inter23:
  "S.invar t2 \<Longrightarrow> S.invar t \<Longrightarrow>
     S.invar (fold (\<lambda>x t. if Tree23_Set.isin t2 x then Tree23_Set.insert x t else t) xs t) \<and>
     S.set (fold (\<lambda>x t. if Tree23_Set.isin t2 x then Tree23_Set.insert x t else t) xs t) =
       (set xs \<inter> S.set t2) \<union> S.set t"
  by (induction xs arbitrary: t) (auto simp: S.invar_insert S.set_insert S.set_isin)

global_interpretation S23: Set2
  where empty = Tree23_Set.empty and insert = Tree23_Set.insert and delete = Tree23_Set.delete
    and isin = Tree23_Set.isin and set = S.set and invar = S.invar
    and union = union23 and inter = inter23 and diff = diff23
  by unfold_locales
    (auto simp: union23_def inter23_def diff23_def fold_insert23 fold_delete23 fold_inter23
                set_inorder23 S.invar_empty S.set_empty)

text \<open>
  \paragraph{(a)} For the choice operator, define \<open>sel23\<close>, which returns the first element at the
  root of a 2-3 tree, and prove its specification:
\<close>

fun sel23 :: "'a tree23 \<Rightarrow> 'a" where
  "sel23 Leaf = undefined"
| "sel23 (Node2 l a r) = a"
| "sel23 (Node3 l a m b r) = a"

lemma choose23: "t \<noteq> Leaf \<Longrightarrow> Tree23_Set.isin t (sel23 t)"
  by (cases t) auto
  \<comment> \<open>Style: procedural one-liner: case analysis on the tree; \<open>auto\<close>.\<close>

text \<open>
  \paragraph{(b)} Prove that 2-3 trees implement the graph ADT. Since the library has already
  proved that they implement \<^locale>\<open>Map\<close> and \<^locale>\<open>Set\<close>, the only proof obligation left
  is the specification of \<open>sel\<close>.
\<close>

global_interpretation G23: Pair_Graph_Specs
  where empty = Tree23_Set.empty and update = Tree23_Map.update and delete = Tree23_Map.delete
    and lookup = Tree23_Map.lookup and adjmap_inv = M.invar
    and vset_empty = Tree23_Set.empty and insert = Tree23_Set.insert
    and vset_delete = Tree23_Set.delete and isin = Tree23_Set.isin
    and t_set = S.set and vset_inv = S.invar and sel = sel23
  defines neighb23 = G23.neighb and add_edge23 = G23.add_edge and graph_inv23 = G23.graph_inv
  by unfold_locales (simp add: Tree23_Set.empty_def choose23)
  \<comment> \<open>\<^theory_text>\<open>global_interpretation\<close> (new) is \<^theory_text>\<open>interpretation\<close> with an extra clause
     \<^theory_text>\<open>defines\<close>: it turns the definitions of the locale, here \<open>neighb\<close> and \<open>add_edge\<close>, into
     constants of their own, which Isabelle can execute. \<open>unfold_locales\<close> (new) is like
     \<open>standard\<close>.\<close>
  \<comment> \<open>Style: procedural one-liner: the remaining obligation is \<open>choose23\<close>, once
     \<open>Tree23_Set.empty\<close> is unfolded to \<open>Leaf\<close>.\<close>

text \<open>
  The next frontier is computed by \<open>next_frontier23\<close>. It goes through the vertices \<open>u\<close> of the
  frontier in order, with \<open>fold\<close> over the list \<open>inorder f\<close>, and collects their neighbourhoods
  with \<open>union23\<close>. It then removes the visited vertices. We prove its specification:
\<close>

definition next_frontier23 ::
  "('v::linorder \<times> 'v tree23) tree23 \<Rightarrow> 'v tree23 \<Rightarrow> 'v tree23 \<Rightarrow> 'v tree23" where
  "next_frontier23 G f vis =
     diff23 (fold (\<lambda>u acc. union23 (neighb23 G u) acc) (inorder f) Tree23_Set.empty) vis"

lemma fold_union23:
  assumes "graph_inv23 G" "S.invar acc"
  shows "S.invar (fold (\<lambda>u acc. union23 (neighb23 G u) acc) xs acc) \<and>
         S.set (fold (\<lambda>u acc. union23 (neighb23 G u) acc) xs acc) =
           (\<Union>u \<in> set xs. S.set (neighb23 G u)) \<union> S.set acc"
  using assms(2)
proof (induction xs arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons u xs)
  have "S.invar (neighb23 G u)"
    using assms(1) by (rule G23.vset_inv_neighb)
  then show ?case
    using Cons by (auto simp: S23.invar_union S23.set_union)
qed

lemma next_frontier23:
  assumes "graph_inv23 G" "S.invar f" "S.invar vis"
  shows "S.invar (next_frontier23 G f vis)"
    and "S.set (next_frontier23 G f vis) =
           (\<Union>u \<in> S.set f. neighbourhood (G23.digraph_abs G) u) - S.set vis"
  using fold_union23[OF assms(1), of Tree23_Set.empty "inorder f"] assms
  by (auto simp: next_frontier23_def S23.invar_diff S23.set_diff G23.neighbourhood_abs
                 S.invar_empty S.set_empty set_inorder23)

text \<open>
  The example graph of the lecture, with the vertices $a, b, c, d, e$ numbered $1, 2, 3, 4, 5$:
\<close>

definition example_edges :: "(nat \<times> nat) list" where
  "example_edges = [(1, 2), (1, 3), (2, 3), (2, 4), (3, 2), (3, 4), (3, 5), (4, 3), (4, 5)]"

definition example_graph :: "(nat \<times> nat tree23) tree23" where
  "example_graph = fold (\<lambda>(u, v) G. add_edge23 G u v) example_edges Tree23_Set.empty"

lemma example_graph_inv: "graph_inv23 example_graph \<and> G23.finite_graph example_graph"
proof -
  have "graph_inv23 G \<and> G23.finite_graph G \<Longrightarrow>
        graph_inv23 (fold (\<lambda>(u, v) G. add_edge23 G u v) es G) \<and>
        G23.finite_graph (fold (\<lambda>(u, v) G. add_edge23 G u v) es G)"
    for es :: "(nat \<times> nat) list" and G :: "(nat \<times> nat tree23) tree23"
  proof (induction es arbitrary: G)
    case Nil
    then show ?case by simp
  next
    case (Cons e es)
    obtain u v where "e = (u, v)"
      by fastforce
    then show ?case
      using Cons.prems Cons.IH[of "add_edge23 G u v"]
      by (simp add: G23.graph_inv_add_edge G23.finite_graph_add_edge)
  qed
  then show ?thesis
    by (simp add: example_graph_def G23.graph_inv_empty G23.finite_graph_empty)
qed

text \<open>BFS on the example graph from \<open>a\<close>, with 2-3 trees, is an interpretation of the locale
  \<^locale>\<open>BFS\<close>:\<close>

global_interpretation BFS_ex: BFS
  where empty = Tree23_Set.empty and update = Tree23_Map.update and delete = Tree23_Map.delete
    and lookup = Tree23_Map.lookup and adjmap_inv = M.invar
    and vset_empty = Tree23_Set.empty and insert = Tree23_Set.insert
    and vset_delete = Tree23_Set.delete and isin = Tree23_Set.isin
    and t_set = S.set and vset_inv = S.invar and sel = sel23
    and union = union23 and inter = inter23 and diff = diff23
    and G = example_graph and s = 1 and next_frontier = "next_frontier23 example_graph"
  defines BFS_example = BFS_ex.BFS_exec and initial_example = BFS_ex.initial_state
proof unfold_locales
  show "S.invar (next_frontier23 example_graph f vis)" if "S.invar f" "S.invar vis" for f vis
    using example_graph_inv that by (simp add: next_frontier23)
  show "S.set (next_frontier23 example_graph f vis) =
          (\<Union>u \<in> S.set f. neighbourhood (G23.digraph_abs example_graph) u) - S.set vis"
    if "S.invar f" "S.invar vis" for f vis
    using example_graph_inv that by (simp add: next_frontier23)
  show "Pair_Graph_Specs.graph_inv Tree23_Map.lookup M.invar S.invar example_graph"
    using example_graph_inv by (simp add: graph_inv23_def)
  show "G23.finite_graph example_graph"
    using example_graph_inv by auto
  show "Pair_Graph_Specs.finite_vsets (S.set :: nat tree23 \<Rightarrow> nat set)"
    unfolding G23.finite_vsets_def by (simp add: S.set_def)
qed

declare BFS_ex.BFS_exec.simps [code]
  \<comment> \<open>The attribute \<open>code\<close> (new) tells Isabelle to execute \<open>BFS_example\<close> with its defining
     equation, which \<^theory_text>\<open>partial_function\<close> proved.\<close>

text \<open>
  \paragraph{(c)} The \<^theory_text>\<open>value\<close> command below runs BFS on the example graph from \<open>a\<close> and
  shows the vertices it visits. \<open>inorder\<close> turns a 2-3 tree into the sorted list of its elements.
  Compare the result with your run of Exercise 9.1. Then run BFS from \<open>b\<close>, by applying
  \<open>BFS_example\<close> to a state of your own. Which vertices are reachable from \<open>b\<close>?
\<close>

value "inorder (visited (BFS_example initial_example))"
value "inorder (visited (BFS_example \<lparr>visited = Tree23_Set.empty, current = Tree23_Set.insert 2 Tree23_Set.empty\<rparr>))"

text \<open>
  \paragraph{Solution.} BFS from \<open>a\<close> visits \<open>[1, 2, 3, 4, 5]\<close>, all vertices, as in
  Exercise 9.1. From \<open>b\<close>, it visits \<open>[2, 3, 4, 5]\<close>: every vertex except \<open>a\<close>, which has no
  incoming edges.
\<close>

(*<*)
end
(*>*)
