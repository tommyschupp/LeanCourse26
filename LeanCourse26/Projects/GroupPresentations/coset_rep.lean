import LeanCourse26.Projects.GroupPresentations.coxeter_n

#click_suggestions

/-
Our goal is to show that |C_n| ≤ (n+1)!. This is done by induction on n and counting left cosets of
the image of the inclusion C_n → C_{n+1}. We want to show that every left coset can be represented
by an element of the form s_i * s_{i+1} * ... * s_n for some i.
We prove this by inducting on the length of a word in the generators of C_{n+1}.
This document sets up the word length induction by proving all the relevant cases.
-/


-- gen i is how we represent the generator s_i
#check gen


/-
We will realize the coset representative s_i * s_{i+1} * ... * s_n as the product of this list.
List.ofFn (gen (n := n)) is the list [gen 0, ..., gen (n-1)]
.drop i.val is the list [gen i, ..., gen (n-1)]
Taking the product of this will then be our coset represetative.
-/
abbrev cr_list {n : ℕ} (i : Fin n) : List (cox_grp n) :=
  ((List.ofFn (gen (n := n))).drop i.val)


/-
First we lay out some useful properties of this list.
-/


-- cr_list i is a list with n - i elements
lemma cr_list_len {n : ℕ} (i : Fin n) : (cr_list i).length = n - i.val := by
  simp


-- The jth element of cr_list i is gen (i + j)
lemma cr_list_elem {n j : ℕ} (i : Fin n) (h : j < n - i.val) (h' : j < (cr_list i).length) :
  (cr_list i)[j] = gen (⟨i.val + j, by omega⟩ : Fin n) := by
  simp


-- Removing the first j - i elements of cr_list i is the same as cr_list j
-- Useful after splitting list using List.take_append_drop
lemma cr_list_drop {n : ℕ} (i j : Fin n) (h : i.val ≤ j.val) :
  (cr_list i).drop (j.val - i.val) = cr_list j := by
  unfold cr_list
  rw [List.drop_drop, Nat.add_sub_of_le h]


-- Removing all but the first element of a list leaves only the first element
lemma list_take_1 {α : Type} {L : List α} (h : 1 ≤ L.length) :
  L.take 1 = [L[0]] := by
  induction L with
  | nil => simp at h
  | cons head tail ih =>
    rw [← zero_add 1, List.take_succ_cons]
    simp


-- The first element of cr_list i is gen i
lemma cr_list_take_1 {n : ℕ} (i : Fin n) :
  (cr_list i).take 1 = [gen i] := by
  have h1 : 1 ≤ (cr_list i).length := by
    rw [cr_list_len]
    omega
  rw [list_take_1 h1, cr_list_elem]
  · simp
  · omega


-- Successive cr_lists are made by preppending the next gen i
lemma cr_list_ind {n : ℕ} (i j : Fin n) (hi : 0 < i.val) (hj : j.val = i.val - 1) :
  cr_list j = [gen j] ++ cr_list i := by
  have hij : i = ⟨j.val + 1, by omega⟩ := by
    rw [Fin.eq_mk_iff_val_eq]
    exact (Nat.sub_eq_iff_eq_add hi).mp (id (Eq.symm hj))
  have hijval : i.val - j.val = 1 := by
    omega
  rw [← List.take_append_drop 1 (cr_list j)]
  nth_rw 2 [← hijval]
  rw [cr_list_drop, cr_list_take_1]
  omega


-- Rephrasing of cr_list ind, cr_list i = [gen i] ++ cr_list (i + 1)
lemma cr_list_ind' {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
  cr_list i = [gen i] ++ cr_list ⟨i.val + 1, h⟩ := by
  let l : Fin n := ⟨i.val + 1, h⟩
  have hilval : i.val = l.val - 1 := by
    rw [Fin.val_mk h, Nat.add_sub_self_right]
  have hl : 0 < l.val := by
    rw [Fin.val_mk]
    apply Nat.add_one_pos
  exact cr_list_ind l i hl hilval


-- Helper for later, cr_list n = [gen n] when in Fin (n + 1)
lemma cr_list_max {n : ℕ} {i : Fin (n + 1)} (h : i.val = n) :
  cr_list i = [gen i] := by
  rw [← cr_list_take_1, List.take_self_eq_iff, cr_list_len, h, Nat.sub_le_iff_le_add']


-- The definition of our coset representative. The product of cr_list
abbrev coset_rep {n : ℕ} (i : Fin n) : cox_grp n :=
  (cr_list i).prod


-- Successive coset_reps are made by multiplying on the left with next gen i
lemma cr_ind {n : ℕ} (i j : Fin n) (hi : 0 < i.val) (hj : j.val = i.val - 1) :
  coset_rep j = (gen j) * (coset_rep i) := by
  unfold coset_rep
  rw [cr_list_ind i j hi hj, List.prod_append, List.prod_singleton]


-- Rephrasing of cr_ind, coset_rep i = gen i * coset_rep (i + 1)
lemma cr_ind' {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
  coset_rep i = (gen i) * (coset_rep ⟨i.val + 1, h⟩) := by
  unfold coset_rep
  rw [cr_list_ind' h, List.prod_append, List.prod_singleton]


-- coset_rep n = gen n when in Fin (n + 1)
lemma cr_max {n : ℕ} {i : Fin (n + 1)} (h : i.val = n) :
  coset_rep i = gen i := by
  unfold coset_rep
  rw [cr_list_max h, List.prod_singleton]



/-
Now we prove the cases relevant to the later proof. These cases explain what
(gen j) * (coset_rep i) looks like based on how i and j are related.
-/


-- The four cases we care about
lemma coset_cases {n : ℕ} (i j : Fin n) : ((j : ℤ) < i - 1) ∨ ((j : ℤ) = i - 1) ∨ ((j : ℤ) = i)
  ∨ ((j : ℤ) > i) := by
  omega




-- If j < i - 1 then gen j and coset_rep i commute
lemma cr_case_1 {n : ℕ} {i j : Fin n} (h : (j : ℤ) < i - 1) :
  Commute (gen j) (coset_rep i) := by
  apply Commute.list_prod_right
  unfold cr_list
  intro x hx
  rw [List.mem_drop_iff_getElem] at hx
  obtain ⟨m, hm, him⟩ := hx
  rw [List.getElem_ofFn] at him
  rw [← him]
  apply rel_4_comm
  nth_rw 2 [Fin.val_mk]
  omega


-- If j = i - 1 then (gen j) * (coset_rep i) = coset_rep j
lemma cr_case_2 {n : ℕ} {i j : Fin n} (h : (j : ℤ) = i - 1) :
  coset_rep j = (gen j) * (coset_rep i) := by
  have hi : 0 < i.val := by omega
  have hval : j.val = i.val - 1 := by omega
  exact cr_ind i j hi hval


-- If j = i then (gen j) * (coset_rep i) = coset_rep (i + 1)
-- The i.val + 1 = n case is covered separately in coset_argument.lean
lemma cr_case_3 {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
  (gen i) * (coset_rep i) = coset_rep ⟨i.val + 1, h⟩ := by
  rw [cr_ind' h, ← mul_assoc]
  nth_rw 2 [rel_1_self_inv i]
  rw [mul_inv_cancel, one_mul]


-- gen i and gen (i + 1) satisfy braid relation
lemma coset_case_4_helper {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
  (gen ⟨i.val + 1, h⟩) * (gen i) * (gen ⟨i.val + 1, h⟩) = (gen i) * (gen ⟨i.val + 1, h⟩) * (gen i)
  := by
  let l : Fin n := ⟨i.val + 1, h⟩
  have hlval : i.val + 1 = l.val := by
    rw [Fin.val_mk h]
  have hil3 : ((gen i) * (gen l)) ^ 3 = 1 := by
    exact gen_cox_rel_2 hlval
  rw [← one_mul (gen l * gen i * gen l), ← hil3, pow_three, ← mul_assoc,
    mul_assoc (gen i * gen l) (gen i * gen l * (gen i * gen l)) (gen l * gen i),
    mul_assoc (gen i * gen l) (gen i * gen l) (gen l * gen i),
    mul_assoc (gen i) (gen l) (gen l * gen i), ← mul_assoc (gen l) (gen l) (gen i), gen_cox_rel_1 l,
    one_mul, gen_cox_rel_1 i, mul_one, mul_assoc, mul_assoc (gen i) (gen l) (gen l),
    gen_cox_rel_1, mul_one]


-- If j = i + 1 then (gen j) * (coset_rep i) = (coset_rep i) * (gen i)
-- Special case of j > i.
lemma cr_case_4_special {n : ℕ} (i : Fin n) (h : i.val + 1 < n) :
  gen ⟨i.val + 1, h⟩ * (coset_rep i) = (coset_rep i) * (gen i) := by
  rw [cr_ind' h]
  unfold coset_rep
  rw [← List.take_append_drop 1 (cr_list ⟨i.val + 1, h⟩), cr_list_take_1, List.prod_append,
    List.prod_singleton, ← mul_assoc, ← mul_assoc, coset_case_4_helper]
  have hlen := cr_list_len ⟨i.val + 1, h⟩
  rw [Fin.val_mk h] at hlen
  by_cases hi2 : i.val + 1 + 1 = n
  · nth_rw 5 [← hi2] at hlen
    rw [Nat.add_sub_self_left] at hlen
    rw [List.drop_eq_nil_of_le]
    · rw [List.prod_nil, mul_one, Monoid.mul_one]
    · linarith
  · have hi2le : i.val + 1 + 1 < n := by
      omega
    let l : Fin n := ⟨i.val + 1 + 1, hi2le⟩
    let j : Fin n := ⟨i.val + 1, h⟩
    have hil : j.val ≤ l.val := by
      rw [Fin.val_mk, Fin.val_mk hi2le]
      exact Nat.le_add_right (↑i + 1) 1
    have hone : l.val - j.val = 1 := by
      rw [Fin.val_mk h, Fin.val_mk, add_tsub_cancel_left]
    nth_rw 2 [← hone]
    nth_rw 4 [← hone]
    rw [cr_list_drop j l hil, mul_assoc]
    nth_rw 3 [Commute.eq ?_]
    · rw [← mul_assoc, ← Monoid.mul_assoc]
    · have hdef : coset_rep l = (cr_list l).prod := by rfl
      rw [← hdef]
      apply cr_case_1
      rw [Fin.val_mk hi2le]
      omega


-- If j > i then (gen j) * (coset_rep i) = (coset_rep i) * gen (j - 1)
lemma cr_case_4 {n : ℕ} {i j : Fin n} (h' : (j : ℤ) > i) :
  (gen j) * (coset_rep i) = (coset_rep i) * (gen ⟨j.val - 1, by omega⟩) := by
  let l : Fin n := ⟨j.val - 1, by omega⟩
  have hil : i.val ≤ l.val := by
    nth_rw 2 [Fin.val_mk]
    omega
  have hijn : j.val > i.val := Int.ofNat_lt.mp h'
  let k := l.val - i.val
  unfold coset_rep
  have hkl : k < (cr_list i).length := by
    rw [cr_list_len]
    omega
  rw [← List.take_append_drop k (cr_list i), List.prod_append, cr_list_drop i l hil, ← mul_assoc]
  nth_rw 2 [Commute.eq ?_]
  · rw [mul_assoc]
    have hjl : j = ⟨l.val + 1, by rw [Fin.val_mk] ; omega⟩ := by
      rw [Fin.eq_mk_iff_val_eq]
      nth_rw 2 [Fin.val_mk]
      omega
    nth_rw 1 [hjl]
    rw [cr_case_4_special, ← mul_assoc]
  · apply Commute.list_prod_right
    intro x hx
    rw [List.mem_take_iff_getElem] at hx
    obtain ⟨m, hm, him⟩ := hx
    grw [Nat.min_le_left] at hm
    have hmn : m < n - i.val := by omega
    rw [cr_list_elem] at him
    · have hmkey := calc
        i.val + m < i.val + k := by linarith
        _ = l.val := by omega
        _ = j.val - 1 := by rw [Fin.val_mk]
      rw [← him]
      apply rel_4_comm
      nth_rw 2 [Fin.val_mk]
      omega
    · assumption
