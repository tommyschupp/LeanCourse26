import LeanCourse26.Projects.GroupPresentations.arb_coxeter

#click_suggestions

-- This file is to work on different strategies for proving the coset cases in the proof.

-- How we denote the generators s_0, ..., s_{n-1} of C_n. gen i = s_i.
#check gen

-- abbrev coset_rep {n : ℕ} (i : Fin n) : cox_grp n :=
--   | 0 => 1
--   | n + 1 => (gen)

-- lemma coset_rep_helper {n i : ℕ} (h : i < n) (h' : 0 < i) : (0 ≤ n - 1 - i) ∧ (n - 1 - i < n)
  -- := by
--   omega

-- Lemma that ensures that n - 1 - i is an element of Fin n if i is a non-zero element of Fin n.
lemma coset_rep_helper {n i : ℕ} (h : i < n) (h' : 0 < i) : (n - 1 - i < n) := by
  omega

/-
Given n > 0 we get a function defining a product P_i of the generators s_0, ..., s_{n-1} of C_n
inductively. P_0 = s_{n-1} and P_{i+1} = s_{n-i-2} * P_i. This means we have
P_0 = s_{n-1}
P_1 = s_{n-2} * s_{n-1}
...
P_{n-1} = s_0 * ... * s_{n-1}
-/
abbrev coset_rep {n : ℕ} (h : 0 < n) : Fin n → cox_grp n
  | ⟨0, _⟩ => gen ⟨n - 1 , by omega⟩
  | ⟨i + 1, H⟩ => gen ⟨n - 1 - (i + 1), (coset_rep_helper H (Nat.succ_pos'))⟩
    * (coset_rep h ⟨i, Nat.lt_of_succ_lt H⟩)


-- POTENTIAL PROBLEM
/-
The hypotheses in case_1 looks very different from case_2. Maybe change them around so they take the
same type of assumptions
-/

-- The original attempt atthis is in arb_coxeter.lean
-- This says P_j = s_j * P_{j-1} which follows from the definition of P_i.
lemma coset_case_2 {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : j.val = i.val + 1) :
  coset_rep h j = gen ⟨n - 1 - j.val, (coset_rep_helper j.isLt (by omega))⟩ * (coset_rep h i) := by
  have H : 1 < n := by
    omega
  -- have H' : (i + (Fin.mk 1 H)).val = i.val + 1 := by
  --   apply Fin.val_add_eq_of_add_lt
  --   rw [← h']
  --   omega
  -- have H'' : (i + (Fin.mk 1 H)).val < n := by
  --   omega
  -- rw [← H'] at h'
  -- have H''' : j = i + (Fin.mk 1 H) := Fin.eq_of_val_eq h'
  -- subst H'''
  -- unfold coset_rep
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


-- The original successful attempt at this is in arb_coxeter.lean
-- This says if j < (n - i - 1) - 1 then s_j commutes with P_i. This follows directly from the
-- relations.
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
    -- simp_rw [Fin.val_mk] at ih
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



-- This says that s_{n-j-1} * P_j = P_{j-1} which follows from the fact that (s_i)^2 = 1.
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




-- If j > n - i - 1 then (gen j) * P_i = P_i * (gen (j-1)). This follows from the helper lemma.
lemma coset_case_4 {n : ℕ} {i j : Fin n} (h : 0 < n) (h' : j.val > n - i.val - 1) :
  (gen j) * (coset_rep h i) = (coset_rep h i) * (gen ⟨j.val - 1, by omega⟩) := by
  -- IDEA: induct on difference between j and n-i-1 or something like that.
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
      -- have hi0 : i = Fin.mk 0 (by omega) := by
      --   exact Fin.eq_mk_iff_val_eq.mpr hi
      -- nth_rw 1 [coset_rep.eq_def]
      -- simp[hi0]
    · by_cases hi : i.val = 1
      · have hi' : i = ⟨1, by omega⟩ := by
          exact Fin.eq_mk_iff_val_eq.mpr hi
        rw [hi] at hk
        have hj : j = ⟨n - 1, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr hk.symm
        have hi'' : coset_rep h i = coset_rep h ⟨1, by omega⟩ := by
          exact (congrArg (coset_rep h) ∘ fun a ↦ hi') n
        have hj' : gen j = gen ⟨n - 1, by omega⟩ := by
          exact (congrArg gen ∘ fun a ↦ hj) n
        -- have hj'' : gen ⟨j.val - 1, by omega⟩ = gen ⟨n - 1 - 1, by omega⟩ := by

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
        -- have hi'' : i.val - 1 = i.val - 1 - 1 + 1 := by omega
        have hi''' : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨i.val - 1 - 1 + 1, by omega⟩ := by
          apply Fin.eq_mk_iff_val_eq.mpr
          rw [Fin.val_mk]
          omega
        rw [hi''']
        rw! (occs := .pos [1]) [coset_rep]
        -- have hnji' : n - 1 - (↑i - 1 - 1 + 1) = j.val := by omega
        have hj'' : j = ⟨n - 1 - (↑i - 1 - 1 + 1), by omega⟩ := by
          apply Fin.eq_mk_iff_val_eq.mpr
          omega
        rw [← hj'', ← mul_assoc, ← mul_assoc]
        have hjval : 0 < j.val := by omega
        rw [coset_case_4_helper hjval]
        -- Need to exact coset_case_2
        have h3z := calc
            j.val - 1 < n - i.val := by omega
            _ = n - (i.val - 1 - 1 + 2) := by omega
            _ = n - (i.val - 1 - 1) - 2 := by omega
        rw [Commute.right_comm]
        -- · simp only [mul_assoc]
        · rw [mul_assoc (gen _) (gen _) (coset_rep h _)]
        -- · rw [mul_assoc
        --     (gen ⟨↑j - 1, Decidable.byContradiction fun a ↦ coset_case_3._proof_1 hjval a⟩)
        --     (gen j)
        --     (coset_rep h
        --       ⟨↑i - 1 - 1,
        --         Nat.lt_of_succ_lt
        --           (Decidable.byContradiction fun a ↦
        --             coset_case_4._proof_1_19 hjge hk hi hi' hnji a)⟩)]
          nth_rw 6 [hj'']
          -- This stuff can be generalized
          have hgen : gen ⟨n - 1 - (↑i - 1 - 1 + 1), by omega⟩ *
            coset_rep h ⟨↑i - 1 - 1, by omega⟩ = coset_rep h ⟨↑i - 1, by omega⟩ := by
            -- have hisub : i.val - 1 = i.val - 1 - 1 + 1 := by omega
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
      -- _ = j.val - (n - 1 - i.val) - (n - i.val) + 1 - ( - (n - i.val) + 1) := by omega
      -- _ = j.val - (n - i.val) + 1 := by omega
      -- _ ≥ j.val - (n - i.val) - 1 := by omega
      -- _ = k := by omega
      -- _ ≥ 0 := by omega
    have habshelp : (j.val : ℤ) - ((n - 1 - (i.val - 1 + 1) : ℕ) : ℤ) =
      (j.val - (n - 1 - (i.val - 1 + 1)) : ℕ) := by
      nth_rw 1 [Nat.cast_sub (n := j.val)]
      omega
      -- rw [Int.ofNat_sub]
      -- swap
      -- · omega
      -- · rw [Int.ofNat_sub]
      --   swap
      --   · omega
      --   ·
          -- rw [Int.natCast_add_one, Int.natCast_pred_of_pos hi, Int.natCast_pred_of_pos h]
    -- have habs := calc
    --   ((j.val : ℤ) - (n - 1 - (i.val - 1 + 1))).natAbs =
    --     ((j.val - (n - 1 - (i.val - 1 + 1)) : ℕ) : ℤ).natAbs := by
    have habs : 1 < ((j.val : ℤ) - ((n - 1 - (i.val - 1 + 1) : ℕ) : ℤ)).natAbs := by
      rw [habshelp, Int.natAbs_natCast]
      linarith
    rw [← mul_assoc, rel_4_comm]
    swap
    · have hnival : (⟨n - 1 - (↑i - 1 + 1), by omega⟩ : Fin n).val = (n - 1 - (↑i - 1 + 1) : ℕ)
        := Nat.sub_add_eq (n - 1) (↑i - 1) 1
      rwa [hnival]
    -- · rw [Fin.val_mk
    --       (coset_rep._proof_6 (↑i - 1)
    --         (Decidable.byContradiction fun a ↦ coset_case_4._proof_1_33 k hi a))]
    --   · assumption
    --   · tauto
    · rw [mul_assoc]
      let l : Fin n := ⟨i.val - 1, by omega⟩
      have hldef : l = ⟨i.val - 1, by omega⟩ := rfl       -- probably unnecessary
      rw [← hldef]                                       -- probably unnecessary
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
        -- rw [hldef,
        --   Fin.val_mk (Decidable.byContradiction fun a ↦ coset_case_4._proof_1_41 k hi hisub a)]
        have hival : (⟨i.val - 1, by omega⟩ : Fin n).val = (i.val - 1 : ℕ) := by
          rw [Fin.val_mk]
        -- rw [hldef,
        --   Fin.val_mk (Decidable.byContradiction fun a ↦ coset_case_4._proof_1_42 k hi hisub a)]
        rw [hldef, hival]
        omega
        -- swap
        -- · exact fun a ↦ Fin.Internal.ofNat n h n
        -- · omega
      specialize ih hlk
      rw [ih, ← mul_assoc]
      nth_rw 7 [hisub]
      rw! (occs := .pos [1]) [coset_rep]
      rfl





















        -- Probably need cases based on whether 2 < n or not
        -- by_cases hn : 3 < n
        -- · have hj0 : 0 < j.val := by omega
        --   have h3z := calc
        --     j.val - 1 < n - i.val := by omega
        --     _ = n - (i.val - 1 - 1 + 2) := by omega
        --     _ = n - (i.val - 1 - 1) - 2 := by omega




        -- have h3z : (j : ℤ) - 1 < n - (i - 1 - 1) - 2 := by














  -- have he : ∃ k : ℕ, k = j.val - i.val - 1 := by
  --   use j.val - i.val - 1
  -- obtain ⟨k, hk⟩ := he
  -- induction k generalizing i with
  -- | zero =>

  -- | succ k ih =>

  -- let l : ℕ := j.val - i.val

  -- obtain ⟨m, hm⟩ := l

  -- have hl : l > 0 := by
  --   omega
  -- have hln : l < n := by
  --   omega
  -- let k : Fin n := Fin.mk l hln
  -- have hk : k.val = l := by
  --   rw [Fin.val_mk]
  -- have hv : j.val = (i + k).val := by
  --   rw [Fin.val_add_eq_of_add_lt]
  --   · omega
  --   · omega
  -- have hijk : j = i + k := by
  --   exact Fin.eq_of_val_eq hv
  -- IDEA COMMENT: inducting directly on l didn't work since you lose l = j.val - i.val
  -- the above is seemingly necessary gymnastics to get around this
  -- obtain ⟨m, hm⟩ := k
