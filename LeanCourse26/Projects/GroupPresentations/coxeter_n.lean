import Mathlib.GroupTheory.Coxeter.Basic    -- Coxeter groups
import Mathlib.Data.Finite.Perm             -- for linarith tactic and working with S_n in symmetric_n.lean

#click_suggestions

#check CoxeterMatrix.Group

/-
In the section below we define the Coxeter group
⟨s_0, ..., s_{n-1} | (s_i)² = 1, s_i s_{i-1} s_i = s_{i-1} s_i s_{i-1}, (s_i s_j)² = 1 if |i-j|>1⟩
for arbitrary n.
Coxeter groups are defined using a matrix that is symmetric and whose entries are 1 iff they lie
on the diagonal.
-/


-- Candidate Coxeter matrix for arbitrary n
abbrev cox_mat_temp (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j =>
    if i.val = j.val then 1
    else if i.val + 1 = j.val then 3
    else if i.val = j.val + 1 then 3
    else 2


-- The Coxeter matrix is symmetric.
lemma cox_mat_temp_is_symm (n : ℕ): (cox_mat_temp n).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  by_cases he : i.val = j.val
  · simp [he]
  · by_cases h1 : i.val + 1 = j.val
    · simp [h1.symm]
    · by_cases h2 : i.val = j.val + 1
      · simp [h2]
      · simp [he, h1, h2]
        simp [Ne.symm he, Ne.symm h2, Ne.symm h1]


-- Elements on diagonal are 1
lemma cox_mat_temp_diagonal {n : ℕ} (i : Fin n) : (cox_mat_temp n) i i = 1 := by
  simp


-- Elements off diagonal are not 1
lemma cox_mat_temp_off_diagonal {n : ℕ} (i j : Fin n) : i ≠ j → (cox_mat_temp n) i j ≠ 1 := by
  intro h
  have h' : i.val ≠ j.val := by
    exact Fin.val_ne_of_ne h
  simp
  split_ifs
  · constructor
    · assumption
    · simp
  · constructor
    · assumption
    · simp
  · constructor
    · assumption
    · simp


-- Coxeter matrix for arbitrary n
abbrev cox_mat (n : ℕ) : CoxeterMatrix (Fin n) where
  M := cox_mat_temp n
  isSymm := cox_mat_temp_is_symm n
  diagonal := cox_mat_temp_diagonal
  off_diagonal := cox_mat_temp_off_diagonal


-- Coxeter group for arbitrary n
abbrev cox_grp (n : ℕ) : Type := CoxeterMatrix.Group (cox_mat n)

#eval cox_mat_temp 3

∏

/-
We want to bound the size of the Coxeter group. Specifically we want to show that |C_n| ≤ (n+1)!
We use the inclusion C_n → C_{n+1} given by s_i ↦ s_i, and count left cosets of the image to prove
this by induction.
-/


-- To define a map between Coxeter groups we start with a map between the respective free groups
abbrev free_cast (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin (n+1)) :=
  FreeGroup.map (Fin.castSucc)


-- Helper lemma for showing the map respects the necessary relations
lemma free_cast_helper_pow {n : ℕ} (i j : Fin n) : (cox_mat_temp n) i j =
  (cox_mat_temp (n+1)) (i.castSucc) (j.castSucc) := by
  simp    -- simp might be the goat


-- The map of free groups descends to map of Coxeter groups
lemma free_cast_resp_rels (n : ℕ) :
  Set.MapsTo (free_cast n) (CoxeterMatrix.relationsSet (cox_mat n))
  (CoxeterMatrix.relationsSet (cox_mat (n + 1))) := by
  intro x hx
  rw [show (cox_mat n).relationsSet =
    Set.range (Function.uncurry (cox_mat n).relation) from rfl,
    Function.uncurry_def,
    show (cox_mat n).relation =
     fun i i' ↦ (FreeGroup.of i * FreeGroup.of i') ^ (cox_mat n).M i i' from rfl]
    at hx
  simp only [Set.mem_range, Prod.exists] at hx
  obtain ⟨a, b, hab⟩ := hx
  rw [← hab, MonoidHom.map_pow, MonoidHom.map_mul, FreeGroup.map.of, FreeGroup.map.of]
  rw [show (cox_mat (n+1)).relationsSet =
    Set.range (Function.uncurry (cox_mat (n+1)).relation) from rfl,
    Function.uncurry_def,
    show (cox_mat (n+1)).relation =
     fun i i' ↦ (FreeGroup.of i * FreeGroup.of i') ^ (cox_mat (n+1)).M i i' from rfl]
  simp only [Set.mem_range, Prod.exists]
  use a.castSucc, b.castSucc
  rw [free_cast_helper_pow a b]


-- The map of Coxeter groups C_n → C_{n+1}
abbrev cox_incl (n : ℕ) : cox_grp n →* cox_grp (n+1) :=
  PresentedGroup.map (free_cast n) (free_cast_resp_rels n)



/-
Before starting the argument where we count the left cosets of the image of the map C_n → C_{n+1},
we will establish some useful properties of this function.
We first single out the generators s_i as elements. Show that these generators satisfy the Coxeter
group relations, and show that the map cox_incl n actually sends s_i ↦ s_i.
-/

-- gen i represents the generator s_i
abbrev gen {n : ℕ} (i : Fin n) : cox_grp n := PresentedGroup.of i


-- Helper lemma for showing (gen i)² = 1
lemma gen_cox_rel_helper_1 {n : ℕ} (i : Fin n) : FreeGroup.of i * FreeGroup.of i
  ∈ (cox_mat n).relationsSet := by
    rw [show (cox_mat n).relationsSet = Set.range (Function.uncurry (cox_mat n).relation) from rfl]
    simp
    use i
    use i
    rw [show (cox_mat n).relation i i = (FreeGroup.of i * FreeGroup.of i) ^ (cox_mat n).M i i from
        rfl,
      CoxeterMatrix.diagonal]
    simp


-- Helper lemma for showing (gen i) (gen i-1) (gen i) = (gen i-1) (gen i) (gen i-1)
-- this is equivalent to ((gen i) (gen i-1))³ = 1, given that (gen j)² = 1 for all j.
lemma gen_cox_rel_helper_2 {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) :
  (FreeGroup.of i * FreeGroup.of j) ^ 3 ∈ (cox_mat n).relationsSet := by
  have h' : i.val ≠ j.val := by
    linarith
  rw [show (cox_mat n).relationsSet = Set.range (Function.uncurry (cox_mat n).relation) from rfl]
  simp
  use i
  use j
  rw [show (cox_mat n).relation i j = (FreeGroup.of i * FreeGroup.of j) ^ (cox_mat n).M i j from
      rfl]
  simp [h', h]    -- For some reason h' is necessary here


-- Other case of the above helper lemma, namely ((gen i-1) (gen i))³ = 1
lemma gen_cox_rel_helper_3 {n : ℕ} {i j : Fin n} (h : i.val = j.val + 1) :
  (FreeGroup.of i * FreeGroup.of j) ^ 3 ∈ (cox_mat n).relationsSet := by
  rw [show (cox_mat n).relationsSet = Set.range (Function.uncurry (cox_mat n).relation) from rfl]
  simp
  use i
  use j
  rw [show (cox_mat n).relation i j = (FreeGroup.of i * FreeGroup.of j) ^ (cox_mat n).M i j from
      rfl]
  simp [h]      -- but it's not necessary here


-- Helper lemma to show that gen i and gen j commute if |i-j|>1.
lemma gen_cox_rel_helper_4 {n : ℕ} {i j : Fin n} (h1 : i.val ≠ j.val) (h2 : i.val + 1 ≠ j.val)
  (h3 : i.val ≠ j.val + 1) : (FreeGroup.of i * FreeGroup.of j) ^ 2 ∈ (cox_mat n).relationsSet := by
  rw [show (cox_mat n).relationsSet = Set.range (Function.uncurry (cox_mat n).relation) from rfl]
  simp
  use i
  use j
  rw [show (cox_mat n).relation i j = (FreeGroup.of i * FreeGroup.of j) ^ (cox_mat n).M i j from
      rfl]
  simp [h1, h2, h3]


-- Reworks lt_abs to use natAbs
theorem lt_natAbs {b : ℤ} {c : ℕ} :
    c < b.natAbs ↔ (c : ℤ) < b ∨ (c : ℤ) < -b := by
  rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, lt_abs]


-- Unifying helper_4 into just |i - j| > 1.
lemma gen_cox_rel_helper_4_natAbs {n : ℕ} {i j : Fin n} (h : 1 < ((i : ℤ) - j).natAbs) :
  (FreeGroup.of i * FreeGroup.of j) ^ 2 ∈ (cox_mat n).relationsSet := by
  have h1' : (i : ℤ) ≠ j := by
    rw[← Int.natAbs_sub_pos_iff]
    linarith
  have h2' : (i : ℤ) + 1 ≠ j := by
    rw[lt_natAbs (b:= (i : ℤ) - j)] at h
    by_cases hc : 1 < (i : ℤ) - j
    · linarith
    · have hc' := h.resolve_left hc
      simp at hc'
      linarith
  have h3' : (i : ℤ) ≠ j + 1 := by
    rw[lt_natAbs (b:= (i : ℤ) - j)] at h
    by_cases hc : 1 < (i : ℤ) - j
    · linarith
    · have hc' := h.resolve_left hc
      simp at hc'
      linarith
  have h1 : i.val ≠ j.val := by
    exact Fin.val_ne_of_ne fun a ↦ h1' (congrArg Nat.cast (congrArg Fin.val a))
  have h2 : i.val + 1 ≠ j.val := by
    exact Ne.symm (Ne.intro fun a ↦ id (Ne.symm h2') (congrArg Nat.cast a))
  have h3 : i.val ≠ j.val + 1 := by
    exact Ne.intro fun a ↦ h3' (congrArg Nat.cast a)
  exact gen_cox_rel_helper_4 h1 h2 h3


-- (gen i)² = 1
lemma gen_cox_rel_1 {n : ℕ} (i : Fin n) : (gen i) * (gen i) = 1 := by
  unfold gen
  unfold PresentedGroup.of
  erw [← MonoidHom.map_mul]
  erw [PresentedGroup.mk_eq_one_iff]
  apply Subgroup.subset_normalClosure
  exact gen_cox_rel_helper_1 i

-- Above implies that (gen i)⁻¹ = gen i
lemma rel_1_self_inv {n : ℕ} (i : Fin n) : (gen i) = (gen i)⁻¹ := by
  rw[← mul_eq_one_iff_eq_inv]
  exact gen_cox_rel_1 i


-- ((gen i) (gen i+1) (gen i)) ^ 3 = 1
lemma gen_cox_rel_2 {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) : ((gen i) * (gen j)) ^ 3 = 1
  := by
  unfold gen
  unfold PresentedGroup.of
  erw [← MonoidHom.map_mul]
  erw [PresentedGroup.mk_eq_one_iff]
  apply Subgroup.subset_normalClosure
  exact gen_cox_rel_helper_2 h


-- ((gen i) (gen i-1) (gen i))³ = 1
lemma gen_cox_rel_3 {n : ℕ} {i j : Fin n} (h : i.val = j.val + 1) : ((gen i) * (gen j)) ^ 3 = 1
  := by
  unfold gen
  unfold PresentedGroup.of
  erw [← MonoidHom.map_mul]
  erw [PresentedGroup.mk_eq_one_iff]
  apply Subgroup.subset_normalClosure
  exact gen_cox_rel_helper_3 h


-- ((gen i) (gen j))² = 1 if |i - j| > 1
lemma gen_cox_rel_4 {n : ℕ} {i j : Fin n} (h : 1 < ((i : ℤ) - j).natAbs) :
  ((gen i) * (gen j)) ^ 2 = 1 := by
  unfold gen
  unfold PresentedGroup.of
  erw [← MonoidHom.map_mul]
  erw [PresentedGroup.mk_eq_one_iff]
  apply Subgroup.subset_normalClosure
  exact gen_cox_rel_helper_4_natAbs h


-- gen i and gen j commute if |i - j| > 1
lemma rel_4_comm {n : ℕ} {i j : Fin n} (h : 1 < ((i : ℤ) - j).natAbs) :
  Commute (gen i) (gen j) := by
  have h : ((gen i) * (gen j)) ^ 2 = 1 :=
    gen_cox_rel_4 h
  rw [sq, ← inv_eq_iff_mul_eq_one, mul_inv_rev, ← rel_1_self_inv, ← rel_1_self_inv] at h
  exact (commute_iff_eq (gen i) (gen j)).mpr (id (Eq.symm h))


-- The map C_n → C_{n+1} sends gen i ↦ gen i
lemma cox_incl_gen_to_gen {n : ℕ} (i : Fin n) : cox_incl n (gen i) = gen (i.castSucc)
  := by
  exact ((fun a ↦ a) ∘ fun a ↦ a) rfl   -- exact? is goated
