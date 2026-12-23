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


-- The cases we want to cover in our coset_case_i lemmas
lemma coset_cases {n : ℕ} (i j : Fin n) : ((j : ℤ) < n - i - 2) ∨ ((j : ℤ) = n - i - 2)
  ∨ ((j : ℤ) = n - i - 1) ∨ ((j : ℤ) > n - i - 1) := by
  omega




-- Lemma that ensures that n - 1 - i is an element of Fin n if i is a non-zero element of Fin n.
lemma coset_rep_helper {n i : ℕ} (h : i < n) (h' : 0 < i) : (n - 1 - i < n) := by
  omega


lemma coset_rep_helper' {n i : ℕ} (h : i < n + 1) (h' : 0 < i) : (n - i < n + 1) := by
  omega


-- The function sending i ↦ s_{n-i-1} * ... * s_{n-1}.
-- For legibility of comments below, denote this product P_i.
-- This is how we enumerate the representatives of the left cosets of the image of the inclusion.
abbrev coset_rep {n : ℕ} (h : 0 < n) : Fin n → cox_grp n
  | ⟨0, _⟩ => gen ⟨n - 1 , by omega⟩
  | ⟨i + 1, H⟩ => gen ⟨n - 1 - (i + 1), (coset_rep_helper H (Nat.succ_pos'))⟩
    * (coset_rep h ⟨i, Nat.lt_of_succ_lt H⟩)


-- Probably ultimately useless since it still requires an input, just a different kind
-- Actually will help since then the coset_cases don't need (h : 0 < n) as an input
-- Or maybe not since we'll have to be doing coset_rep' (n - 1) so it actually doesn't help.
abbrev coset_rep' (n : ℕ) : Fin (n + 1) → cox_grp (n + 1)
  | ⟨0, _⟩ => gen ⟨n, by omega⟩
  | ⟨i + 1, H⟩ => gen ⟨n - (i + 1), (coset_rep_helper' H (Nat.succ_pos'))⟩
    * (coset_rep' n ⟨i, Nat.lt_of_succ_lt H⟩)


-- This says P_j = s_j * P_{j-1} which follows from the definition of P_j.
lemma coset_case_2 {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : j.val = i.val + 1) :
  coset_rep h j = gen ⟨n - 1 - j.val, (coset_rep_helper j.isLt (by omega))⟩ * (coset_rep h i) := by
  have H : 1 < n := by
    omega
  have H' : i.val + 1 < n := by
    omega
  have H'' : j = ⟨(i.val + 1), H'⟩ := Fin.eq_mk_iff_val_eq.mpr h'
  subst H''
  simp
  nth_rw 1 [coset_rep]


-- Rephrasing of coset_case_2
lemma coset_case_2' {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : (j : ℤ) = n - i.val - 2) :
  coset_rep h ⟨n - 1 - j.val, by omega⟩ = gen j * (coset_rep h i) := by
  have hn : 1 < n := by omega
  have hj : j.val = n - i.val - 2 := by omega
  let l : Fin n := ⟨n - 1 - j.val, by omega⟩
  have hldef : l.val = n - 1 - j.val := by
    exact tsub_eq_tsub_of_add_eq_add rfl
  have hn : n > i.val - 2 := by omega
  have hl : l.val = i.val + 1 := by
    rw [hldef, hj]
    omega
  have hj' : j.val = n - 1 - l.val := by omega
  have hjl : j = ⟨n - 1 - l.val, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr hj'
  nth_rw 6 [hjl]
  rw [← coset_case_2 h hl]


-- If j < (n - i - 1) - 1 then s_j commutes with P_i. This follows directly from the relations.
lemma coset_case_1 {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : j.val < n - i.val - 2) :
  Commute (gen j) (coset_rep h i) := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    simp at h'
    unfold coset_rep
    let index := (Fin.mk (n-1) (by omega) : Fin n)
    have hi : index.val = n-1 := by
      rw [Fin.val_mk]
    have habs : 1 < ((j : ℤ) - index).natAbs := by
      rw [hi]
      omega
    exact rel_4_comm habs
  | succ k ih =>
    unfold coset_rep
    have hf : n - 1 - (k + 1) < n := by
      omega
    let index := (Fin.mk (n - 1 - (k + 1)) hf : Fin n)
    have hi : index.val = n - 1 - (k + 1) := by
      rw [Fin.val_mk]
    rw [Fin.val_mk hk] at h'
    have habs : 1 < ((j : ℤ) - index).natAbs := by
      omega
    have hcom : Commute (gen j) (gen index) := by
      exact rel_4_comm habs
    rw [Nat.sub_add_eq, Nat.sub_right_comm] at h'
    have hk' : k < n := by
      omega
    have h'' : j < n - k - 2 := by
      omega
    specialize ih hk'
    rw [Fin.val_mk hk'] at ih
    specialize ih h''
    apply Commute.mul_right
    · assumption
    · assumption


lemma coset_case_1_z {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : (j : ℤ) < n - i - 2) :
  Commute (gen j) (coset_rep h i) := by
  have h'n : j.val < n - i.val - 2 := by omega
  exact coset_case_1 h h'n


-- s_{n-j-1} * P_j = P_{j-1} which follows from the fact that (s_i)^2 = 1.
lemma coset_case_3 {n : ℕ} {j : Fin n} (h : 0 < n) (h' : 0 < j.val) :
  gen ⟨n - 1 - j.val, (coset_rep_helper j.isLt (by omega))⟩ * (coset_rep h j) =
  coset_rep h ⟨j.val - 1, by omega⟩ := by
  let i := (⟨j.val - 1, by omega⟩ : Fin n)
  have hi : i.val = j.val - 1 := by
    rw [Fin.val_mk]
  have hjv : j.val = i.val + 1 := by
    omega
  have hj : j = ⟨i.val + 1, by omega⟩ := by
    exact Fin.eq_mk_iff_val_eq.mpr hjv
  nth_rw 4 [hj]
  nth_rw 1 [coset_rep]
  simp
  have hn : n - 1 - (i.val + 1) = n - 1 - j.val := by
    omega
  have hn' : (⟨n - 1 - (i.val + 1), by omega⟩ : Fin n) = ⟨n - 1 - j.val, by omega⟩ := by
    exact Fin.eq_mk_iff_val_eq.mpr hn
  rw [hn', ← mul_assoc]
  rw [gen_cox_rel_1, one_mul]


lemma coset_case_3_z_disj {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : (j : ℤ) = n - i - 1) :
  gen j * (coset_rep h i) = coset_rep h ⟨i.val - 1, by omega⟩ ∨ (gen j * coset_rep h i = 1) := by
  have hn0 : NeZero n := ⟨by omega⟩   -- so that we can use 0 in hi0
  have h'n : j.val = n - i.val - 1 := by omega
  have hjv : j.val = n - 1 - i.val := by omega
  by_cases hi0 : i = ⟨0, h⟩
  · right
    nth_rw 1 [hi0]
    rw [coset_rep]
    rw [hi0, Fin.val_mk h, Nat.sub_zero] at h'n
    rw! [← h'n]
    rw [Fin.eta]
    exact gen_cox_rel_1 j
  · left
    rw [Fin.eq_mk_iff_val_eq] at hi0
    apply Nat.pos_of_ne_zero at hi0
    have hj : j = ⟨n - 1 - i.val, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr hjv
    nth_rw 1 [hj]
    exact coset_case_3 h hi0


lemma coset_case_3_z_ge_0 {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : (j : ℤ) = n - i - 1)
  (hi : 0 < i.val) : gen j * (coset_rep h i) = coset_rep h ⟨i.val - 1, by omega⟩ := by
  have hjv : j.val = n - 1 - i.val := by omega
  have hj : j = ⟨n - 1 - i.val, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr hjv
  nth_rw 1 [hj]
  exact coset_case_3 h hi


lemma coset_case_3_z_e_0 {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : (j : ℤ) = n - i - 1)
  (hi : 0 = i.val) : gen j * coset_rep h i = 1 := by
  have hi0 : i = ⟨0, h⟩ := Eq.symm (Fin.eq_of_val_eq hi)
  have h'n : j.val = n - i.val - 1 := by omega
  have hjv : j.val = n - 1 - i.val := by omega
  nth_rw 1 [hi0]
  rw [coset_rep]
  rw [hi0, Fin.val_mk h, Nat.sub_zero] at h'n
  rw! [← h'n]
  rw [Fin.eta]
  exact gen_cox_rel_1 j










-- For j > 0 we have s_j * s_{j-1} * s_j = s_{j-1} * s_j * s_{j-1}
lemma coset_case_4_helper {n : ℕ} {j : Fin n} (h : 0 < j.val) :
  (gen j) * (gen ⟨j - 1, by omega⟩) * (gen j) =
  gen ⟨j - 1, by omega⟩ * (gen j) * gen ⟨j - 1, by omega⟩ := by
  let i : Fin n := ⟨j - 1, by omega⟩
  have hival : i.val = j.val - 1 := by
    rw [Fin.val_mk]
  have hi : i = ⟨j - 1, by omega⟩ := by
    exact Fin.eq_mk_iff_val_eq.mpr hival
  have hv : i.val + 1 = j.val := by
    omega
  have hij3 : ((gen i) * (gen j)) ^ 3 = 1 := by
    exact gen_cox_rel_2 hv
  rw [← hi, ← one_mul (gen j * gen i * gen j), ← hij3, pow_three, ← mul_assoc,
    mul_assoc (gen i * gen j) (gen i * gen j * (gen i * gen j)) (gen j * gen i),
    mul_assoc (gen i * gen j) (gen i * gen j) (gen j * gen i),
    mul_assoc (gen i) (gen j) (gen j * gen i), ← mul_assoc (gen j) (gen j) (gen i), gen_cox_rel_1 j,
    one_mul, gen_cox_rel_1 i, mul_one, mul_assoc, mul_assoc (gen i) (gen j) (gen j),
    gen_cox_rel_1, mul_one]


lemma coset_case_4_helper' {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
  (gen ⟨i.val + 1, h⟩) * (gen i) * (gen ⟨i.val + 1, h⟩) = (gen i) * (gen ⟨i.val + 1, h⟩) * (gen i)
  := by
  let l : Fin n := ⟨i.val + 1, h⟩
  have hl : 0 < l.val := by
    rw [Fin.val_mk]
    exact Nat.zero_lt_succ ↑i
  have hil : i.val = l.val - 1 := by
    rw [Fin.val_mk h, Nat.add_sub_cancel]
  have hi : i = ⟨l.val - 1, by omega⟩ := by
    rw! (occs := .pos [1]) [Fin.val_mk h]
    rw! (occs := .pos [1]) [← hil]
    simp
  nth_rw 2 [hi]
  nth_rw 4 [hi]
  nth_rw 6 [hi]
  exact (coset_case_4_helper hl)




-- maybe want lemma saying coset rep can be split. maybe define coset rep ' that takes tewo inputs
-- the start andending indices


-- If j > n - i - 1 then s_j * P_i = P_i * s_{j-1}. This follows from the helper lemma.
-- This is proven by inducting on the difference between j and n - i - 1.
lemma coset_case_4 {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : j.val > n - i.val - 1) :
  (gen j) * (coset_rep h i) = (coset_rep h i) * (gen ⟨j.val - 1, by omega⟩) := by
  apply Order.le_of_sub_one_lt at h'
  have he : ∃ k : ℕ, k = j.val - (n - i.val) := by
    use j.val - (n - i.val)
  obtain ⟨k, hk⟩ := he
  induction k generalizing i with
  | zero =>
    rw [eq_tsub_iff_add_eq_of_le h'] at hk
    simp at hk
    by_cases hi : i.val = 0
    · rw [hi] at h'
      simp at h'
      have hjn : j.val ≥ n := by omega
      have hj : j.val < n := by omega
      linarith
    · by_cases hi : i.val = 1
      · have hi' : i = ⟨1, by omega⟩ := by
          exact Fin.eq_mk_iff_val_eq.mpr hi
        rw [hi] at hk
        have hj : j = ⟨n - 1, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr hk.symm
        have hi'' : coset_rep h i = coset_rep h ⟨1, by omega⟩ := by
          exact (congrArg (coset_rep h) ∘ fun a ↦ hi') n
        have hj' : gen j = gen ⟨n - 1, by omega⟩ := by
          exact (congrArg gen ∘ fun a ↦ hj) n
        rw [hi'']
        unfold coset_rep
        simp
        unfold coset_rep
        rw [hj']
        rw! (occs := .pos [1]) [← hk]
        have hn : 0 < n - 1 := by omega
        exact coset_case_4_helper hn
      · rename_i hjge hi0
        have hi : i.val ≥ 2 := by omega
        let l : Fin n := ⟨i - 1, by omega⟩
        have hi' : i = ⟨i.val - 1 + 1, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr (by omega)
        nth_rw 1 [hi']
        rw! (occs := .pos [1]) [coset_rep]
        have hnji : n - 1 - (↑i - 1 + 1) = j.val - 1 := by omega
        have hj' : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨n - 1 - (↑i - 1 + 1), by omega⟩ := by
          apply Fin.eq_mk_iff_val_eq.mpr
          rw [Fin.val_mk]
          omega
        rw [← hj']
        have hi''' : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨i.val - 1 - 1 + 1, by omega⟩ := by
          apply Fin.eq_mk_iff_val_eq.mpr
          rw [Fin.val_mk]
          omega
        rw [hi''']
        rw! (occs := .pos [1]) [coset_rep]
        have hj'' : j = ⟨n - 1 - (↑i - 1 - 1 + 1), by omega⟩ := by
          apply Fin.eq_mk_iff_val_eq.mpr
          omega
        rw [← hj'', ← mul_assoc, ← mul_assoc]
        have hjval : 0 < j.val := by omega
        rw [coset_case_4_helper hjval]
        have h3z := calc
            j.val - 1 < n - i.val := by omega
            _ = n - (i.val - 1 - 1 + 2) := by omega
            _ = n - (i.val - 1 - 1) - 2 := by omega
        rw [Commute.right_comm]
        · rw [mul_assoc (gen _) (gen _) (coset_rep h _)]
          nth_rw 6 [hj'']
          -- This stuff can be generalized
          have hgen : gen ⟨n - 1 - (↑i - 1 - 1 + 1), by omega⟩ *
            coset_rep h ⟨↑i - 1 - 1, by omega⟩ = coset_rep h ⟨↑i - 1, by omega⟩ := by
            have hifin : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨i.val - 1 - 1 + 1, by omega⟩ := by
              apply Fin.eq_mk_iff_val_eq.mpr
              rw [Fin.val_mk]
              omega
            rw [hifin]
            rw! (occs := .pos [1]) [coset_rep]
            rfl
          rw [hgen, hj']
          have hi1gen : gen ⟨n - 1 - (↑i - 1 + 1), by omega⟩ * coset_rep h ⟨↑i - 1, by omega⟩
            = coset_rep h i := by
            nth_rw 11 [hi']
            rw! (occs := .pos [1]) [coset_rep]
            rfl
          rw [hi1gen]
        · exact coset_case_1 h h3z
  | succ k ih =>
    rename_i hj
    have hi : i.val > 0 := by
      by_contra
      omega
    have hisub : i = ⟨i.val - 1 + 1, by omega⟩ := by
      apply Fin.eq_mk_iff_val_eq.mpr
      omega
    nth_rw 1 [hisub]
    rw! (occs := .pos [1]) [coset_rep]
    have hgeq := calc
      j.val - (n - 1 - (i.val - 1 + 1)) = j.val - (n - 1 - i.val) := by omega
      _ = j.val - (n - 1 - i.val) - k + k := by omega
      _ = j.val - (n - 1 - i.val) - (j.val - (n - i.val) - 1) + k := by omega
      _ = k + 2 := by omega
      _ ≥ 2 := by omega
    have habshelp : (j.val : ℤ) - ((n - 1 - (i.val - 1 + 1) : ℕ) : ℤ) =
      (j.val - (n - 1 - (i.val - 1 + 1)) : ℕ) := by
      nth_rw 1 [Nat.cast_sub (n := j.val)]
      omega
    have habs : 1 < ((j.val : ℤ) - ((n - 1 - (i.val - 1 + 1) : ℕ) : ℤ)).natAbs := by
      rw [habshelp, Int.natAbs_natCast]
      linarith
    rw [← mul_assoc, rel_4_comm]
    swap
    · have hnival : (⟨n - 1 - (↑i - 1 + 1), by omega⟩ : Fin n).val = (n - 1 - (↑i - 1 + 1) : ℕ)
        := Nat.sub_add_eq (n - 1) (↑i - 1) 1
      rwa [hnival]
    · rw [mul_assoc]
      let l : Fin n := ⟨i.val - 1, by omega⟩
      have hlg := calc
        j = k + 1 + (n - i.val) := by omega
        _ ≥ 1 + (n - i.val) := by omega
        _ > n - i.val := by omega
        _ = n - (i.val - 1) - 1 := by omega
        _ = n - l.val - 1 := by exact Nat.sub_succ' (n - (↑i - 1)) 0
      specialize ih hlg
      have hlge : j.val ≥ n - l.val := by
        exact Nat.le_of_pred_lt hlg
      specialize ih hlge
      have hlk : k = j.val - (n - l.val) := by
        have hival : (⟨i.val - 1, by omega⟩ : Fin n).val = (i.val - 1 : ℕ) := by
          rw [Fin.val_mk]
        rw [hival]
        omega
      specialize ih hlk
      rw [ih, ← mul_assoc]
      nth_rw 7 [hisub]
      rw! (occs := .pos [1]) [coset_rep]
      rfl


lemma coset_case_4_z {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : (j : ℤ) > n - i - 1) :
  (gen j) * (coset_rep h i) = (coset_rep h i) * (gen ⟨j.val - 1, by omega⟩) := by
  have h'n : j.val > n - i.val - 1 := by omega
  exact coset_case_4 h h'n
