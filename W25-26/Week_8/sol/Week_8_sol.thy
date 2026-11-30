(*<*)
theory Week_8_sol
  imports Main
begin
(*>*)

text \<open>\ExerciseSheet{8}{Abstract Data Types (Solutions)}\<close>

text \<open>\paragraph{About these solutions.} Every Isabelle proof method (e.g.\ \<open>rule\<close>, \<open>simp\<close>),
      Isar keyword (e.g.\ \<open>have\<close>, \<open>also\<close>), attribute (e.g.\ \<open>OF\<close>, \<open>of\<close>) and method modifier
      (e.g.\ \<open>arbitrary:\<close>, \<open>simp add:\<close>) is explained in a short comment, marked ---, the first
      time it appears in the solutions, in sheet order from Week 1. Later uses are not explained
      again, so if you meet an unfamiliar construct, look for its first use in an earlier solution.
      Each proof is also labelled with its style; the module's preferred style is declarative (Isar),
      where every step states what it proves.\<close>

text \<open>
  In this sheet we implement two abstract data types with the 2-3 trees of Week 7: the Set ADT
  from the lecture, and a Map ADT.
\<close>

text \<open>The Set ADT from the lecture:\<close>

locale Set =
  fixes empty :: "'s"
  fixes insert :: "'a \<Rightarrow> 's \<Rightarrow> 's"
  fixes isin :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
  fixes set :: "'s \<Rightarrow> 'a set"
  fixes invar :: "'s \<Rightarrow> bool"
  assumes set_empty: "set empty = {}"
  assumes set_isin: "invar s \<Longrightarrow> isin s x = (x \<in> set s)"
  assumes set_insert: "invar s \<Longrightarrow> set (insert x s) = set s \<union> {x}"
  assumes invar_empty: "invar empty"
  assumes invar_insert: "invar s \<Longrightarrow> invar (insert x s)"

text \<open>
  The 2-3 trees of Week 7, with search and insertion as in the lecture, and the structural
  invariant \<open>complete\<close>:
\<close>

datatype 'a tree23 = Leaf
  | Node2 "'a tree23" 'a "'a tree23"
  | Node3 "'a tree23" 'a "'a tree23" 'a "'a tree23"

fun height :: "'a tree23 \<Rightarrow> nat" where
  "height Leaf = 0"
| "height (Node2 l _ r) = max (height l) (height r) + 1"
| "height (Node3 l _ m _ r) = max (height l) (max (height m) (height r)) + 1"

fun complete :: "'a tree23 \<Rightarrow> bool" where
  "complete Leaf = True"
| "complete (Node2 l _ r) = (height l = height r \<and> complete l \<and> complete r)"
| "complete (Node3 l _ m _ r) =
     (height l = height m \<and> height m = height r \<and> complete l \<and> complete m \<and> complete r)"

fun isin :: "'a::linorder tree23 \<Rightarrow> 'a \<Rightarrow> bool" where
  "isin Leaf x = False"
| "isin (Node2 l a r) x =
     (if x < a then isin l x else
      if x > a then isin r x
      else True)"
| "isin (Node3 l a m b r) x =
     (if x < a then isin l x else
      if x = a then True else
      if x < b then isin m x else
      if x = b then True
      else isin r x)"

datatype 'a up\<^sub>i = Eq\<^sub>i "'a tree23" | Of "'a tree23" 'a "'a tree23"

fun tree\<^sub>i :: "'a up\<^sub>i \<Rightarrow> 'a tree23" where
  "tree\<^sub>i (Eq\<^sub>i t) = t"
| "tree\<^sub>i (Of l a r) = Node2 l a r"

fun h\<^sub>i :: "'a up\<^sub>i \<Rightarrow> nat" where
  "h\<^sub>i (Eq\<^sub>i t) = height t"
| "h\<^sub>i (Of l a r) = height l"

fun ins :: "'a::linorder \<Rightarrow> 'a tree23 \<Rightarrow> 'a up\<^sub>i" where
  "ins x Leaf = Of Leaf x Leaf"
| "ins x (Node2 l a r) =
     (if x < a then (case ins x l of
                       Eq\<^sub>i l' \<Rightarrow> Eq\<^sub>i (Node2 l' a r)
                     | Of l1 b l2 \<Rightarrow> Eq\<^sub>i (Node3 l1 b l2 a r)) else
      if x > a then (case ins x r of
                       Eq\<^sub>i r' \<Rightarrow> Eq\<^sub>i (Node2 l a r')
                     | Of r1 b r2 \<Rightarrow> Eq\<^sub>i (Node3 l a r1 b r2))
      else Eq\<^sub>i (Node2 l a r))"
| "ins x (Node3 l a m b r) =
     (if x < a then (case ins x l of
                       Eq\<^sub>i l' \<Rightarrow> Eq\<^sub>i (Node3 l' a m b r)
                     | Of l1 c l2 \<Rightarrow> Of (Node2 l1 c l2) a (Node2 m b r)) else
      if x = a then Eq\<^sub>i (Node3 l a m b r) else
      if x < b then (case ins x m of
                       Eq\<^sub>i m' \<Rightarrow> Eq\<^sub>i (Node3 l a m' b r)
                     | Of m1 c m2 \<Rightarrow> Of (Node2 l a m1) c (Node2 m2 b r)) else
      if x = b then Eq\<^sub>i (Node3 l a m b r)
      else (case ins x r of
              Eq\<^sub>i r' \<Rightarrow> Eq\<^sub>i (Node3 l a m b r')
            | Of r1 c r2 \<Rightarrow> Of (Node2 l a m) b (Node2 r1 c r2)))"

text \<open>
  HOL already has a function \<open>insert\<close>, which inserts an element into a set; \<open>hide_const\<close> hides
  it, so that we can use the name for 2-3 trees.
\<close>

hide_const insert

definition insert :: "'a::linorder \<Rightarrow> 'a tree23 \<Rightarrow> 'a tree23" where
  "insert x t = tree\<^sub>i (ins x t)"

text \<open>Insertion preserves completeness (Exercise 7.1):\<close>

lemma complete_ins: "complete t \<Longrightarrow> complete (tree\<^sub>i (ins a t)) \<and> h\<^sub>i (ins a t) = height t"
  by (induction t) (auto split!: if_split up\<^sub>i.split)

lemma complete_insert: "complete t \<Longrightarrow> complete (insert a t)"
  by (simp add: insert_def complete_ins)

text \<open>\Exercise{Implementing the Set ADT with 2-3 Trees}\<close>

text \<open>
  In the lecture, we implemented the Set ADT with 2-3 trees:
  \begin{center}
  \begin{tabular}{l}
  \<^theory_text>\<open>interpretation T23: Set\<close>\\
  \quad\<^theory_text>\<open>where empty = Leaf and isin = isin and insert = insert and set = set_tree23\<close>\\
  \quad\<^theory_text>\<open>and invar = "\<lambda>t. bst23 t \<and> complete t"\<close>
  \end{tabular}
  \end{center}
  Here \<open>set_tree23 t\<close> is the set of elements of the tree \<open>t\<close>, which the \<open>datatype\<close> command
  defines automatically, and \<open>bst23\<close> is the ordering invariant of 2-3 trees.

  \paragraph{(a)} Define \<open>bst23\<close>, first pen-and-paper and then in Isabelle: in a node
  \<open>Node2 l a r\<close>, the elements of \<open>l\<close> are smaller than \<open>a\<close> and those of \<open>r\<close> are greater; in a
  node \<open>Node3 l a m b r\<close>, the elements of \<open>l\<close> are smaller than \<open>a\<close>, those of \<open>m\<close> lie between \<open>a\<close>
  and \<open>b\<close>, those of \<open>r\<close> are greater than \<open>b\<close>, and \<open>a < b\<close>. State the condition on \<open>m\<close> as two
  separate conditions, \<open>a < x\<close> and \<open>x < b\<close> for all \<open>x\<close> in \<open>m\<close>: this makes the proofs below
  easier.
\<close>

fun bst23 :: "'a::linorder tree23 \<Rightarrow> bool" where
  "bst23 Leaf = True"
| "bst23 (Node2 l a r) =
     ((\<forall>x \<in> set_tree23 l. x < a) \<and> (\<forall>x \<in> set_tree23 r. a < x) \<and> bst23 l \<and> bst23 r)"
| "bst23 (Node3 l a m b r) =
     ((\<forall>x \<in> set_tree23 l. x < a) \<and> (\<forall>x \<in> set_tree23 m. a < x) \<and> (\<forall>x \<in> set_tree23 m. x < b) \<and>
      (\<forall>x \<in> set_tree23 r. b < x) \<and> a < b \<and> bst23 l \<and> bst23 m \<and> bst23 r)"
  \<comment> \<open>\<open>a < b\<close> is needed: if \<open>m\<close> is \<open>Leaf\<close>, the conditions on \<open>m\<close> say nothing about \<open>a\<close> and \<open>b\<close>.\<close>

text \<open>\paragraph{(b)} Prove that \<open>isin\<close> and \<open>insert\<close> are correct:\<close>

lemma isin_set_tree23: "bst23 t \<Longrightarrow> isin t x = (x \<in> set_tree23 t)"
  by (induction t) auto
  \<comment> \<open>Style: procedural one-liner: structural induction; \<open>auto\<close>.\<close>

lemma set_ins: "set_tree23 (tree\<^sub>i (ins x t)) = set_tree23 t \<union> {x}"
proof (induction t)
  case Leaf
  then show ?case by simp
next
  case (Node2 l a r)
  then show ?case by (cases "ins x l"; cases "ins x r") auto
next
  case (Node3 l a m b r)
  then show ?case by (cases "ins x l"; cases "ins x m"; cases "ins x r") auto
qed
  \<comment> \<open>\<open>cases "ins x l"\<close> splits the goal into one goal per constructor of the result of
     \<open>ins x l\<close>: \<open>Eq\<^sub>i l'\<close> and \<open>Of l1 b l2\<close>, with the assumption \<open>ins x l = Eq\<^sub>i l'\<close> or
     \<open>ins x l = Of l1 b l2\<close>. \<open>auto\<close> then rewrites the induction hypothesis with it, so that it
     speaks about \<open>l'\<close>, or \<open>l1\<close>, \<open>b\<close> and \<open>l2\<close>. The combinator \<open>m\<^sub>1; m\<^sub>2\<close> (new) applies the method
     \<open>m\<^sub>2\<close> to all goals produced by \<open>m\<^sub>1\<close>.\<close>
  \<comment> \<open>Style: declarative (Isar) skeleton: structural induction; in each case, case analysis on the
     results of \<open>ins\<close> (\<open>cases\<close> on a term, new) and \<open>auto\<close>.\<close>

lemma set_tree23_insert: "set_tree23 (insert x t) = set_tree23 t \<union> {x}"
  by (simp add: insert_def set_ins)
  \<comment> \<open>Style: procedural one-liner: \<open>simp\<close> with the definition of \<open>insert\<close> and the lemma about \<open>ins\<close>.\<close>

text \<open>
  For the ordering invariant we need to know that the elements of the tree returned by \<open>ins\<close> are
  still bounded, and that bounds are transitive:
\<close>

lemma ball_ins: "\<forall>y \<in> set_tree23 t. P y \<Longrightarrow> P x \<Longrightarrow> \<forall>y \<in> set_tree23 (tree\<^sub>i (ins x t)). P y"
  by (simp add: set_ins)
  \<comment> \<open>Style: procedural one-liner: \<open>simp\<close> with \<open>set_ins\<close>.\<close>

lemma ball_less_trans: "\<forall>y \<in> A. y < a \<Longrightarrow> a < b \<Longrightarrow> \<forall>y \<in> A. y < (b::'a::linorder)"
  by auto

lemma ball_greater_trans: "\<forall>y \<in> A. b < y \<Longrightarrow> a < b \<Longrightarrow> \<forall>y \<in> A. (a::'a::linorder) < y"
  by auto

lemma bst23_ins: "bst23 t \<Longrightarrow> bst23 (tree\<^sub>i (ins x t))"
proof (induction t)
  case Leaf
  then show ?case by simp
next
  case (Node2 l a r)
  then show ?case
    using ball_ins[of l "\<lambda>y. y < a" x] ball_ins[of r "\<lambda>y. a < y" x]
    by (auto split!: if_split up\<^sub>i.split)
next
  case (Node3 l a m b r)
  consider (left) "x < a" | (a) "x = a" | (mid) "a < x" "x < b" | (b) "x = b" | (right) "b < x"
    by fastforce
  then show ?case
  proof cases
    case left
    then show ?thesis using Node3 ball_ins[of l "\<lambda>y. y < a" x] by (cases "ins x l") auto
  next
    case a
    then show ?thesis using Node3.prems by auto
  next
    case mid
    then show ?thesis using Node3 ball_ins[of m "\<lambda>y. a < y" x] ball_ins[of m "\<lambda>y. y < b" x]
      by (cases "ins x m") (auto intro: ball_less_trans ball_greater_trans)
  next
    case b
    then show ?thesis using Node3.prems by auto
  next
    case right
    then show ?thesis using Node3 ball_ins[of r "\<lambda>y. b < y" x] by (cases "ins x r") auto
  qed
qed
  \<comment> \<open>\<open>ball_ins[of l "\<lambda>y. y < a" x]\<close> instantiates \<open>P\<close> with the bound \<open>\<lambda>y. y < a\<close>: if all elements
     of \<open>l\<close> and \<open>x\<close> are smaller than \<open>a\<close>, so are all elements of \<open>tree\<^sub>i (ins x l)\<close>. After the
     case analysis on \<open>ins x l\<close>, \<open>auto\<close> rewrites it to a fact about the parts of the result.\<close>
  \<comment> \<open>\<^theory_text>\<open>consider\<close> (new), with cases named \<open>left\<close>, \<open>a\<close> and so on, states that one of the listed cases
     holds (here proved by \<open>fastforce\<close>, a variant of \<open>auto\<close> that fails rather than leave goals
     open, new); \<^theory_text>\<open>proof cases\<close> then treats the cases one by one, under the given names. When a
     3-node is split, its keys are rearranged: the transitivity lemmas, given to \<open>auto\<close> as
     introduction rules (\<open>intro:\<close>, new), let it carry the bounds over.\<close>
  \<comment> \<open>Style: declarative (Isar): structural induction; for 3-nodes, a case split on the position of
     \<open>x\<close> (\<^theory_text>\<open>consider\<close>, new), and in each case \<open>cases\<close> on the result of \<open>ins\<close> and \<open>auto\<close>.\<close>

lemma bst23_insert: "bst23 t \<Longrightarrow> bst23 (insert x t)"
  by (simp add: insert_def bst23_ins)
  \<comment> \<open>Style: as for \<open>set_tree23_insert\<close>.\<close>

text \<open>\paragraph{(c)} Prove the interpretation:\<close>

interpretation T23: Set
  where empty = Leaf and isin = isin and insert = insert and set = set_tree23
    and invar = "\<lambda>t. bst23 t \<and> complete t"
proof (standard, goal_cases)
  case 1
  show ?case by simp
next
  case (2 s x)
  then show ?case by (simp add: isin_set_tree23)
next
  case (3 s x)
  show ?case by (rule set_tree23_insert)
next
  case 4
  show ?case by simp
next
  case (5 s x)
  then show ?case by (simp add: bst23_insert complete_insert)
qed
  \<comment> \<open>\<^theory_text>\<open>interpretation\<close> (new) instantiates the parameters of the locale and asks us to prove its
     assumptions for the instances. The method \<open>standard\<close> (new) turns them into one goal each,
     in the order of the \<^theory_text>\<open>assumes\<close>; \<open>goal_cases\<close> (new) names these goals \<open>1\<close>, \<open>2\<close> and so on, so
     that \<^theory_text>\<open>case (2 s x)\<close> picks the second goal and names its variables \<open>s\<close> and \<open>x\<close>.\<close>
  \<comment> \<open>Style: declarative (Isar): one case per locale assumption (\<^theory_text>\<open>interpretation\<close>, new);
     each by \<open>simp\<close> with the lemmas above.\<close>

text \<open>
  Every definition and lemma of the locale is now available for 2-3 trees, with the prefix \<open>T23\<close>:
  for example, \<open>T23.set_insert\<close> is the lemma @{thm T23.set_insert}.
\<close>

text \<open>\Exercise{A Map ADT, Implemented with 2-3 Trees}\<close>

text \<open>
  A map associates keys of type \<open>'k\<close> with values of type \<open>'v\<close>. Its interface consists of the empty
  map \<open>empty\<close>, an operation \<open>update k v m\<close> that associates the key \<open>k\<close> with the value \<open>v\<close> in the
  map \<open>m\<close>, and an operation \<open>lookup m k\<close> that returns the value associated with \<open>k\<close>: \<open>Some v\<close>,
  or \<open>None\<close> if there is none.

  As the model we use HOL's maps, which are functions of type \<open>'k \<Rightarrow> 'v option\<close>. The function
  \<open>lookup\<close> itself serves as the abstraction function: \<open>lookup m\<close> is the map that \<open>m\<close> represents.
  The empty map is \<open>\<lambda>_. None\<close>, and \<open>f(k := Some v)\<close> is the function \<open>f\<close> with the value at
  \<open>k\<close> changed to \<open>Some v\<close>.

  \paragraph{(a)} Complete the specification of the Map ADT: add the assumptions to the
  locale below, in the style of the Set ADT.
\<close>

locale Map =
  fixes empty :: "'m"
  fixes update :: "'k \<Rightarrow> 'v \<Rightarrow> 'm \<Rightarrow> 'm"
  fixes lookup :: "'m \<Rightarrow> 'k \<Rightarrow> 'v option"
  fixes invar :: "'m \<Rightarrow> bool"
  assumes map_empty: "lookup empty = (\<lambda>_. None)"
  assumes map_update: "invar m \<Longrightarrow> lookup (update k v m) = (lookup m)(k := Some v)"
  assumes invar_empty: "invar empty"
  assumes invar_update: "invar m \<Longrightarrow> invar (update k v m)"

text \<open>
  \paragraph{(b)} Implement the Map ADT with 2-3 trees whose elements are pairs \<open>(k, v)\<close> of a
  key and a value, ordered by the keys. Define \<open>lookup\<close>, like \<open>isin\<close>, and \<open>upd\<close>, like \<open>ins\<close>:
  if the key is already in the tree, \<open>upd\<close> replaces its value.
\<close>

fun lookup :: "('k::linorder \<times> 'v) tree23 \<Rightarrow> 'k \<Rightarrow> 'v option" where
  "lookup Leaf x = None"
| "lookup (Node2 l (a, b) r) x =
     (if x < a then lookup l x else
      if x > a then lookup r x
      else Some b)"
| "lookup (Node3 l (a1, b1) m (a2, b2) r) x =
     (if x < a1 then lookup l x else
      if x = a1 then Some b1 else
      if x < a2 then lookup m x else
      if x = a2 then Some b2
      else lookup r x)"

fun upd :: "'k::linorder \<Rightarrow> 'v \<Rightarrow> ('k \<times> 'v) tree23 \<Rightarrow> ('k \<times> 'v) up\<^sub>i" where
  "upd x y Leaf = Of Leaf (x, y) Leaf"
| "upd x y (Node2 l (a, b) r) =
     (if x < a then (case upd x y l of
                       Eq\<^sub>i l' \<Rightarrow> Eq\<^sub>i (Node2 l' (a, b) r)
                     | Of l1 c l2 \<Rightarrow> Eq\<^sub>i (Node3 l1 c l2 (a, b) r)) else
      if x > a then (case upd x y r of
                       Eq\<^sub>i r' \<Rightarrow> Eq\<^sub>i (Node2 l (a, b) r')
                     | Of r1 c r2 \<Rightarrow> Eq\<^sub>i (Node3 l (a, b) r1 c r2))
      else Eq\<^sub>i (Node2 l (x, y) r))"
| "upd x y (Node3 l (a1, b1) m (a2, b2) r) =
     (if x < a1 then (case upd x y l of
                        Eq\<^sub>i l' \<Rightarrow> Eq\<^sub>i (Node3 l' (a1, b1) m (a2, b2) r)
                      | Of l1 c l2 \<Rightarrow> Of (Node2 l1 c l2) (a1, b1) (Node2 m (a2, b2) r)) else
      if x = a1 then Eq\<^sub>i (Node3 l (x, y) m (a2, b2) r) else
      if x < a2 then (case upd x y m of
                        Eq\<^sub>i m' \<Rightarrow> Eq\<^sub>i (Node3 l (a1, b1) m' (a2, b2) r)
                      | Of m1 c m2 \<Rightarrow> Of (Node2 l (a1, b1) m1) c (Node2 m2 (a2, b2) r)) else
      if x = a2 then Eq\<^sub>i (Node3 l (a1, b1) m (x, y) r)
      else (case upd x y r of
              Eq\<^sub>i r' \<Rightarrow> Eq\<^sub>i (Node3 l (a1, b1) m (a2, b2) r')
            | Of r1 c r2 \<Rightarrow> Of (Node2 l (a1, b1) m) (a2, b2) (Node2 r1 c r2)))"

definition update :: "'k::linorder \<Rightarrow> 'v \<Rightarrow> ('k \<times> 'v) tree23 \<Rightarrow> ('k \<times> 'v) tree23" where
  "update x y t = tree\<^sub>i (upd x y t)"

text \<open>
  The invariant: the keys are ordered, and the tree is complete. The tree of the keys of \<open>t\<close> is
  \<open>map_tree23 fst t\<close>, where \<open>map_tree23 f t\<close> applies \<open>f\<close> to every element of \<open>t\<close> and
  \<open>fst (k, v) = k\<close>; the \<open>datatype\<close> command defines \<open>map_tree23\<close> automatically, like
  \<open>set_tree23\<close>. So the invariant is \<open>bst23 (map_tree23 fst t) \<and> complete t\<close>.

  Similarly, \<open>map_up\<^sub>i f u\<close> applies \<open>f\<close> to every element of \<open>u :: 'a up\<^sub>i\<close>. The library lemma
  @{thm tree23.set_map} relates \<open>map_tree23\<close> and \<open>set_tree23\<close>, where \<open>f ` A\<close> is the image of the
  set \<open>A\<close> under \<open>f\<close>; we add it to the simplifier:
\<close>

declare tree23.set_map [simp]
  \<comment> \<open>\<^theory_text>\<open>declare th [simp]\<close> (new) adds the lemma \<open>th\<close> to the simplifier, for the rest of the
     theory.\<close>

text \<open>
  \paragraph{(c)} Prove the interpretation
  \begin{center}
  \begin{tabular}{l}
  \<^theory_text>\<open>interpretation T23_Map: Map\<close>\\
  \quad\<^theory_text>\<open>where empty = Leaf and update = update and lookup = lookup\<close>\\
  \quad\<^theory_text>\<open>and invar = "\<lambda>t. bst23 (map_tree23 fst t) \<and> complete t"\<close>
  \end{tabular}
  \end{center}
  through the following lemmas. On the keys, \<open>upd\<close> does exactly what \<open>ins\<close> does:
\<close>

lemma keys_upd: "map_up\<^sub>i fst (upd x y t) = ins x (map_tree23 fst t)"
  by (induction t) (auto split!: if_split up\<^sub>i.split)
  \<comment> \<open>Style: procedural one-liner: structural induction; \<open>auto\<close> with case splitting, as for
     \<open>complete_ins\<close>.\<close>

lemma map_tree\<^sub>i: "map_tree23 f (tree\<^sub>i u) = tree\<^sub>i (map_up\<^sub>i f u)"
  by (cases u) auto
  \<comment> \<open>Style: procedural one-liner: case analysis on \<open>u\<close>; \<open>auto\<close>.\<close>

lemma keys_tree_upd: "map_tree23 fst (tree\<^sub>i (upd x y t)) = tree\<^sub>i (ins x (map_tree23 fst t))"
  by (simp add: map_tree\<^sub>i keys_upd)
  \<comment> \<open>Style: procedural one-liner: \<open>simp\<close> with the two lemmas above.\<close>

lemma bst23_update: "bst23 (map_tree23 fst t) \<Longrightarrow> bst23 (map_tree23 fst (update x y t))"
  by (simp add: update_def keys_tree_upd bst23_ins)
  \<comment> \<open>Style: procedural one-liner: the keys of the new tree are those of \<open>tree\<^sub>i (ins x _)\<close>, and
     Exercise 1 showed that \<open>ins\<close> preserves \<open>bst23\<close>.\<close>

lemma complete_upd: "complete t \<Longrightarrow> complete (tree\<^sub>i (upd x y t)) \<and> h\<^sub>i (upd x y t) = height t"
  by (induction t) (auto split!: if_split up\<^sub>i.split)
  \<comment> \<open>Style: as for \<open>complete_ins\<close>.\<close>

lemma complete_update: "complete t \<Longrightarrow> complete (update x y t)"
  by (simp add: update_def complete_upd)
  \<comment> \<open>Style: as for \<open>complete_insert\<close>.\<close>

lemma ball_upd:
  assumes "\<forall>p \<in> set_tree23 t. P (fst p)" and "P x"
  shows "\<forall>p \<in> set_tree23 (tree\<^sub>i (upd x y t)). P (fst p)"
proof -
  have "\<forall>k \<in> set_tree23 (tree\<^sub>i (ins x (map_tree23 fst t))). P k"
    using ball_ins[of "map_tree23 fst t" P x] assms by simp
  then show ?thesis by (simp add: keys_tree_upd[of x y t, symmetric])
qed
  \<comment> \<open>Style: declarative (Isar): \<open>ball_ins\<close> for the keys, then \<open>keys_tree_upd\<close>, used from right to
     left (\<open>[symmetric]\<close>).\<close>

lemma lookup_upd:
  "bst23 (map_tree23 fst t) \<Longrightarrow>
     lookup (tree\<^sub>i (upd x y t)) z = (if z = x then Some y else lookup t z)"
proof (induction x y t rule: upd.induct)
  case (1 x y)
  then show ?case by simp
next
  case (2 x y l a b r)
  consider (left) "x < a" | (a) "x = a" | (right) "a < x" by fastforce
  then show ?case
  proof cases
    case left
    then show ?thesis using "2.IH"(1) "2.prems" ball_upd[of l "\<lambda>k. k < a" x y]
      by (cases "upd x y l") (auto split!: if_split split: if_split_asm)
  next
    case a
    then show ?thesis by auto
  next
    case right
    then show ?thesis using "2.IH"(2) "2.prems"
      by (cases "upd x y r") (auto split!: if_split split: if_split_asm)
  qed
next
  case (3 x y l a1 b1 m a2 b2 r)
  consider (left) "x < a1" | (a1) "x = a1" | (mid) "a1 < x" "x < a2" | (a2) "x = a2" | (right) "a2 < x"
    by fastforce
  then show ?case
  proof cases
    case left
    then show ?thesis using "3.IH"(1) "3.prems" ball_upd[of l "\<lambda>k. k < a1" x y]
      by (cases "upd x y l") (auto split!: if_split split: if_split_asm)
  next
    case a1
    then show ?thesis using "3.prems" by auto
  next
    case mid
    then show ?thesis
      using "3.IH"(2) "3.prems" ball_upd[of m "\<lambda>k. a1 < k" x y] ball_upd[of m "\<lambda>k. k < a2" x y]
      by (cases "upd x y m") (auto split!: if_split split: if_split_asm)
  next
    case a2
    then show ?thesis using "3.prems" by auto
  next
    case right
    then show ?thesis using "3.IH"(3) "3.prems"
      by (cases "upd x y r") (auto split!: if_split split: if_split_asm)
  qed
qed
  \<comment> \<open>Computation induction (\<open>upd.induct\<close>) splits the pairs in the nodes into keys and values.
     Its induction hypotheses are conditional: \<open>"2.IH"(1)\<close>, the first one of case \<open>2\<close>, holds when
     \<open>x < a\<close>. If a node is split, the search for \<open>z\<close> compares \<open>z\<close> with the key moved up, \<open>fst c\<close>:
     \<open>ball_upd\<close> tells us where that key lies. \<open>split: if_split_asm\<close> lets \<open>auto\<close> also split \<open>if\<close>
     expressions in the assumptions (here, in the induction hypotheses, after \<open>lookup\<close> is
     unfolded).\<close>
  \<comment> \<open>Style: declarative (Isar): computation induction; case split on the position of \<open>x\<close>
     (\<^theory_text>\<open>consider\<close>), \<open>cases\<close> on the result of \<open>upd\<close>, and \<open>auto\<close>.\<close>

lemma lookup_update:
  "bst23 (map_tree23 fst t) \<Longrightarrow> lookup (update x y t) = (lookup t)(x := Some y)"
  by (simp add: update_def lookup_upd fun_eq_iff)
  \<comment> \<open>\<open>fun_eq_iff\<close> states that two functions are equal if they agree on every argument:
     \<open>(f = g) = (\<forall>x. f x = g x)\<close>.\<close>
  \<comment> \<open>Style: procedural one-liner: \<open>simp\<close> with the pointwise lemma and \<open>fun_eq_iff\<close>.\<close>

interpretation T23_Map: Map
  where empty = Leaf and update = update and lookup = lookup
    and invar = "\<lambda>t. bst23 (map_tree23 fst t) \<and> complete t"
proof (standard, goal_cases)
  case 1
  show ?case by (simp add: fun_eq_iff)
next
  case (2 m k v)
  then show ?case by (simp add: lookup_update)
next
  case 3
  show ?case by simp
next
  case (4 m k v)
  then show ?case by (simp add: bst23_update complete_update)
qed
  \<comment> \<open>Style: declarative (Isar): one case per locale assumption, as for \<open>T23\<close>.\<close>

(*<*)
end
(*>*)
