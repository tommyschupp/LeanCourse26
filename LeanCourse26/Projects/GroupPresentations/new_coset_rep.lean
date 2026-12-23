import LeanCourse26.Projects.GroupPresentations.edit_coset_reps

#click_suggestions

/-
testing
-/

lemma onele3 : 1 < 3 := by omega

#check List.prod
#check List.drop
#check (([1, 2, 3, 4] : List (Fin 5)).map (gen (n := 5))).get (0 : Fin 4)

#check ([1, 2, 3, 4] : List (Fin 5))

#eval List.range' 2 4
#check (⟨(1 : ℕ), by omega⟩ : Fin 3)
#eval Fin.mk 1 onele3


abbrev cr_n_list (i n : ℕ): List ℕ := (List.range' i (n - i + 1)).reverse

#eval cr_n_list 2 5
#check Fin.mk

abbrev cr_n_to_fin {i n : ℕ} (h : i < n) : Fin n := Fin.mk i h
abbrev cr_fin_to_cox {n : ℕ} (i : Fin n) : cox_grp n := gen i

abbrev cr_map {i n : ℕ} (h : i < n) : cox_grp n := cr_fin_to_cox (cr_n_to_fin h)

-- abbrev coset_rep_2 {n : ℕ} (h : 0 < n) (i : Fin n) : cox_grp n :=
--   ((cr_n_list i.val n).map (cr_map i.isLt)).prod

#check List.ofFn

#eval ([0,1,2,3,4,5,6,7,8,9].drop 3).reverse


/-
List.ofFn (gen (n := n)) is the list [gen 0, ..., gen (n-1)]
.drop i.val is the list [gen i, ..., gen (n-1)]
.prod is the element (gen i) * ... * (gen (n-1)) in cox_grp n
This should be equal to coset_rep h n-i.val-1 or something like that
-/
abbrev cr_list {n : ℕ} (i : Fin n) : List (cox_grp n) :=
  ((List.ofFn (gen (n := n))).drop i.val)


lemma cr_list_len {n : ℕ} (i : Fin n) : (cr_list i).length = n - i.val := by
  simp


lemma cr_list_elem {n j : ℕ} (i : Fin n) (h : j < n - i.val) (h' : j < (cr_list i).length) :
  (cr_list i)[j] = gen (⟨i.val + j, by omega⟩ : Fin n) := by
  simp


#check List.ext_getElem
#check List.getElem_append_right

lemma cr_list_ind {n : ℕ} (i j : Fin n) (hi : 0 < i.val) (hj : j.val = i.val - 1) :
  cr_list j = [gen j] ++ cr_list i := by
  apply List.ext_getElem
  · rw [cr_list_len, List.length_append, cr_list_len, List.length_singleton]
    omega
  · intro k hk1 hk2
    by_cases hk3 : k = 0
    · rw! (occs := .pos [1]) [hk3]
      rw! (occs := .pos [3]) [hk3]
      rw [List.getElem_append_left]
      · rw [cr_list_elem]
        · rw [List.getElem_singleton]
          simp
        · omega
      · rw [List.length_singleton]
        omega
    · rw [List.getElem_append_right]
      · rw! [List.length_singleton]
        rw [cr_list_elem, cr_list_elem]
        · rw! (occs := .pos [1]) [hj]
          rw! (occs := .pos [1]) [← Nat.add_sub_assoc ?_ ↑i]
          · rw! (occs := .pos [1]) [Nat.sub_add_comm ?_]
            · rfl
            · omega
          · omega
        · rw [cr_list_len, hj] at hk1
          omega
        · rwa [cr_list_len] at hk1
      · rw [List.length_singleton]
        omega
    -- by_cases hk3 : k < (cr_list i).length
    -- · rw [List.getElem_append_left, cr_list_elem, cr_list_elem]
    --   · rwa [cr_list_len] at hk3
    --   · rwa [cr_list_len] at hk1
    --   · assumption
    -- · rw [cr_list_len] at hk3
    --   rw [cr_list_len, hj] at hk1
    --   grw [tsub_tsub_le_tsub_add] at hk1
    --   rw [Nat.not_lt] at hk3
    --   rw [Nat.lt_add_one_iff] at hk1
    --   have hk4 : k = n - i.val := by
    --     omega
    --   rw! (occs := .pos [1]) [hk4]
    --   rw! (occs := .pos [3]) [hk4]
    --   rw [cr_list_elem, List.getElem_concat_length]
    --   · rw! (occs := .pos [1]) [tsub_tsub_tsub_cancel_left ?_]
    --     · rw! (occs := .pos [1]) [← hj]
    --       simp
    --     · omega
    --   · rw [cr_list_len]
    --   · omega


-- Useful after splitting list using List.take_append_drop
lemma cr_list_drop {n : ℕ} (i j : Fin n) (h : i.val ≤ j.val) :
  (cr_list i).drop (j.val - i.val) = cr_list j := by
  unfold cr_list
  rw [List.drop_drop, Nat.add_sub_of_le h]



lemma list_take_1 {α : Type} {L : List α} (h : 1 ≤ L.length) :
  L.take 1 = [L[0]] := by
  induction L with
  | nil => simp at h
  | cons head tail ih =>
    rw [← zero_add 1, List.take_succ_cons]
    simp


lemma cr_list_take_1 {n : ℕ} (i : Fin n) :
  (cr_list i).take 1 = [gen i] := by
  have h1 : 1 ≤ (cr_list i).length := by
    rw [cr_list_len]
    omega
  rw [list_take_1 h1, cr_list_elem]
  · simp
  · omega


lemma cr_list_ind' {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
  cr_list i = [gen i] ++ cr_list ⟨i.val + 1, h⟩ := by
  let l : Fin n := ⟨i.val + 1, h⟩
  have hil : i.val ≤ l.val := by
    rw [Fin.val_mk h]
    exact Nat.le_add_right (↑i) 1
  have hilval : l.val - i.val = 1 := by
    rw [Fin.val_mk]
    simp
  rw [← List.take_append_drop 1 (cr_list i)]
  nth_rw 2 [← hilval]
  rw [cr_list_take_1, cr_list_drop i l hil]






#check List.take_append_drop
#check List.getElem_take      -- This will also be useful after doing that



abbrev coset_rep_2 {n : ℕ} (i : Fin n) : cox_grp n :=
  (cr_list i).prod


-- New coset rep starts with gen j instead of gen (n - j - 1).
lemma cr_ind {n : ℕ} (i j : Fin n) (hi : 0 < i.val) (hj : j.val = i.val - 1) :
  coset_rep_2 j = (gen j) * (coset_rep_2 i) := by
  unfold coset_rep_2
  rw [cr_list_ind i j hi hj, List.prod_append, List.prod_singleton]


lemma cr_ind' {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
  coset_rep_2 i = (gen i) * (coset_rep_2 ⟨i.val + 1, h⟩) := by
  unfold coset_rep_2
  rw [cr_list_ind' h, List.prod_append, List.prod_singleton]




#check Nat.le_induction


-- Sanity check, making sure the new coset rep is same as old one.
lemma cr_compare {n : ℕ} (i : Fin n) (h : 0 < n) :
  coset_rep_2 ⟨n - i - 1, by omega⟩ = coset_rep h i := by
  obtain ⟨k, hk⟩ := i
  rw! (occs := .pos [1]) [Fin.val_mk hk]
  have h1 : (⟨k, hk⟩ : Fin n).val = k := by
    rw [Fin.val_mk]
  induction k with
  | zero =>
    let l : Fin n := ⟨n - 1, by omega⟩
    rw [coset_rep]
    simp
    unfold coset_rep_2
    have hlen : (cr_list l).length = 1 := by
      simp
      rw [Fin.val_mk]
      omega
    have helem : (cr_list l)[0] = gen l := by
      have h1 : 0 < n - l.val := by omega
      have h1' : 0 < (cr_list l).length := by
        rwa [cr_list_len]
      exact cr_list_elem l h1 h1'
    have hsing := List.length_eq_one_iff.1 hlen
    have hhelp : cr_list l = [gen l] := by
      obtain ⟨a, ha⟩ := hsing
      simp [ha] at helem
      rw [ha, helem]
    rw [hhelp]
    simp
    rfl
  | succ i ih =>
    let m : Fin n := ⟨n - (i + 1), by omega⟩
    let l : Fin n := ⟨n - (i + 1) - 1, by omega⟩
    have hm : 0 < m.val := by
      rw [Fin.val_mk]
      omega
    have hl : l.val = m.val - 1 := by
      rw [Fin.val_mk, Fin.val_mk]
    rw [cr_ind m l hm hl]
    rw [coset_rep]
    have hi : i < n := by omega
    specialize ih hi
    nth_rw 1 [Fin.val_mk hi] at ih
    specialize ih rfl
    rw [← ih]
    rw! (occs := .pos [1]) [Nat.sub_sub n i 1]
    rw [mul_left_inj]
    rw! [Nat.sub_right_comm]
    rfl




#check List.take_append_drop

#check Commute.list_prod_right



lemma cr_case_1 {n : ℕ} {i j : Fin n} (h : (j : ℤ) < i - 1) :
  Commute (gen j) (coset_rep_2 i) := by
  apply Commute.list_prod_right
  unfold cr_list
  intro x hx
  rw [List.mem_drop_iff_getElem] at hx
  obtain ⟨m, hm, him⟩ := hx             -- This was the trick, needed 3 things in the langles
  rw [List.getElem_ofFn] at him
  rw [← him]
  apply rel_4_comm
  nth_rw 2 [Fin.val_mk]
  omega



lemma cr_case_2 {n : ℕ} {i j : Fin n} (h : (j : ℤ) = i - 1) :
  coset_rep_2 j = (gen j) * (coset_rep_2 i) := by
  have hi : 0 < i.val := by omega
  have hval : j.val = i.val - 1 := by omega
  exact cr_ind i j hi hval



-- This should be all we need since if (j : ℤ) = i then j = i. Also I think we will have j + 1 < n
-- giving us i + 1 < n.
lemma cr_case_3 {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
  (gen i) * (coset_rep_2 i) = coset_rep_2 ⟨i.val + 1, h⟩ := by
  rw [cr_ind' h, ← mul_assoc]
  nth_rw 2 [rel_1_self_inv i]
  rw [mul_inv_cancel, one_mul]




lemma cr_case_4_special {n : ℕ} (i : Fin n) (h : i.val + 1 < n) :
  gen ⟨i.val + 1, h⟩ * (coset_rep_2 i) = (coset_rep_2 i) * (gen i) := by
  rw [cr_ind' h]
  unfold coset_rep_2
  rw [← List.take_append_drop 1 (cr_list ⟨i.val + 1, h⟩), cr_list_take_1, List.prod_append,
    List.prod_singleton, ← mul_assoc, ← mul_assoc, coset_case_4_helper']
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
    · have hdef : coset_rep_2 l = (cr_list l).prod := by rfl
      rw [← hdef]
      apply cr_case_1
      rw [Fin.val_mk hi2le]
      omega


lemma cr_case_4 {n : ℕ} {i j : Fin n} (h' : (j : ℤ) > i) :
  (gen j) * (coset_rep_2 i) = (coset_rep_2 i) * (gen ⟨j.val - 1, by omega⟩) := by
  let l : Fin n := ⟨j.val - 1, by omega⟩
  have hil : i.val ≤ l.val := by
    nth_rw 2 [Fin.val_mk]
    omega
  have hijn : j.val > i.val := Int.ofNat_lt.mp h'
  let k := l.val - i.val
  unfold coset_rep_2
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

























/-
below might not be necessary
-/

abbrev cr_list_cut {n : ℕ} (i j : Fin n) :=
  ((List.ofFn (gen (n := n))).drop i.val).take (j.val - i.val + 1)


lemma cr_list_cut_compare {n : ℕ} (i : Fin n) (h : 0 < n) :
  cr_list i = cr_list_cut i ⟨n-1, by omega⟩ := by
  unfold cr_list_cut
  sorry
