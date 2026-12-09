import LeanCourse26.Projects.GroupPresentations.reworking_coset_argument

#click_suggestions

open Nat      -- Necessary to use ! insead of Nat.factorial
open Equiv    -- Allows us to use swap instead of Equiv.swap to represent transpositions




/-
NOTE: succ_cast n is redundant, it would be cleaner to use .castSucc
-/



abbrev sym_grp (n : ℕ) : Type := Equiv.Perm (Fin n)

-- Order of S₅ is 5!
lemma sym_grp_card (n : ℕ) : Nat.card (sym_grp n) = n ! := by
  rw [Nat.card_perm, card_fin]


-- Swaps satisfy first relation of Coxeter group, check below there might be easier way to do
lemma swap_order (n : ℕ) (a b : (Fin n)) (h : a ≠ b) : orderOf (swap a b) = 2 := by
  have hs : (swap a b).IsSwap := by
    rwa [Perm.swap_isSwap_iff]
  exact Perm.IsSwap.orderOf hs

-- Maybe would like to remove the a ≠ b and c ≠ d assumptions
lemma disj_swap_comm (n : ℕ) {a b c d : (Fin n)}
  (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
  (hbc : b ≠ c) (hbd : b ≠ d) :
  (swap a b) * (swap c d) = (swap c d) * (swap a b) := by
  -- intro h
  apply Perm.Disjoint.commute
  rw [Perm.disjoint_iff_disjoint_support, Perm.support_swap, Perm.support_swap]
  · simp
    constructor
    · constructor
      · rw [← ne_eq]
        exact hac.symm
      · rw [← ne_eq]
        exact hbc.symm
    · constructor
      · rw [← ne_eq]
        exact had.symm
      · rw [← ne_eq]
        exact hbd.symm
  · exact hcd
  · exact hab


-- Swaps satisfy third relation of Coxeter group
lemma disj_swap_ord (n : ℕ) {a b c d : (Fin n)}
  (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
  (hbc : b ≠ c) (hbd : b ≠ d) :
  ((swap a b) * (swap c d)) ^ 2 = 1 := by
  -- intro h
  -- obtain ⟨hab, hcd, hac, had, hbc, hbd⟩ := h
  rw [sq, mul_assoc, ← mul_assoc (swap c d) (swap a b) (swap c d)]
  rw [(disj_swap_comm n) hcd hab hac.symm hbc.symm had.symm hbd.symm, mul_swap_mul_self,
    swap_mul_self]



-- Swaps satisfy second relation of Coxeter group
lemma adj_swap_ord_neq (n : ℕ) {a b c : (Fin n)}
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
  ((swap a b) * (swap b c)) ^ 3 = 1 := by
  -- have : Perm.support_swap_mul_swap
  -- obtain ⟨hab, hac, hbc⟩ := h
  have h3 : Perm.IsThreeCycle (swap a b * swap b c) := by
    rw [swap_comm]
    exact Perm.isThreeCycle_swap_mul_swap_same hab.symm hbc hac
  have ho : orderOf ((swap a b) * (swap b c)) = 3 := by
    exact Perm.IsThreeCycle.orderOf h3
  rw [← ho, pow_orderOf_eq_one]



-- These are the minimal assumptions we need for later
lemma adj_swap_ord (n : ℕ) {a b c : (Fin n)}
  (hab : a ≠ b) (hbc : b ≠ c) :
  ((swap a b) * (swap b c)) ^ 3 = 1 := by
  by_cases hac : a = c
  · rw[hac, swap_comm, swap_mul_self]
    simp
  · exact adj_swap_ord_neq n hab hac hbc


-- Coercion from Fin 4 to Fin 5
-- Fin.CastLE converts Fin n to Fin m provided hypothesis that n ≤ m.
-- abbrev caster (n : ℕ) : Fin n → Fin (n + 1) := succ_cast n
-- abbrev caster (n : ℕ) : Fin n → Fin (n + 1) := fun m ↦ Fin.castLE (by simp) m
-- This definition is a little cleaner but messes with proofs down the line
-- abbrev caster : Fin 4 → Fin 5 := Fin.castSucc


lemma caster_val {n : ℕ} (a : Fin n) : a.val = (succ_cast n a).val := rfl


lemma caster_helper {n : ℕ} (a b : Fin n) (ha : a.val + 1 = b.val) :
    a.succ  = succ_cast n b := by
  ext
  rw [← caster_val]
  simp
  assumption


lemma caster_helper_2 {n : ℕ} (a : Fin n) : succ_cast n a = ⟨a, by omega⟩ := rfl


-- lemma caster_helper {n : ℕ} (a b : Fin n) (ha : a.val + 1 = b.val) :
--     Fin.succ (a) = succ_cast n b := by
--   ext
--   -- unfold caster
--   rw [← caster_val]
--   simp
--   rw[ha]


-- Used in proof below
-- lemma caster_helper {n : ℕ} {a b : Fin n} (h : a.val + 1 = b.val) : (caster n a) + 1 = caster b
--   := by
--   ext
--   -- unfold caster
--   rw [← caster_val, Fin.val_add, ← caster_val, Fin.val_one, h]
--   simp
--   have h' : b.val < 4 := Fin.prop b
--   linarith

-- abbrev F (n : ℕ) : Fin n → sym_grp (n + 1) :=
--   fun i ↦ swap (succ_cast n i) (⟨i.val + 1, by omega⟩)
abbrev F (n : ℕ) : Fin n → sym_grp (n + 1) := fun m ↦ swap (succ_cast n m) (Fin.succ m)


-- lemma F_helper {n : ℕ} (i j : Fin n) (h : i.val + 1 = j.val) : F n j = F n ⟨i.val + 1, by omega⟩
--   := by
--   have hj : j = ⟨i.val + 1, by omega⟩ := by
--     rw [Fin.eq_mk_iff_val_eq]
--     symm
--     assumption
--   nth_rw 1 [hj]



lemma F_resp_rels (n : ℕ): ∀ r ∈ (cox_mat n).relationsSet, (FreeGroup.lift (F n)) r = 1 := by
  intro r hr
  rw [show (cox_mat n).relationsSet =
    Set.range (Function.uncurry (cox_mat n).relation) from rfl,
    Function.uncurry_def,
    show (cox_mat n).relation =
     fun i i' ↦ (FreeGroup.of i * FreeGroup.of i') ^ (cox_mat n).M i i' from rfl]
    at hr
  simp only [Set.mem_range, Prod.exists] at hr
  simp [cox_mat_temp] at hr
  obtain ⟨a, b, hab⟩ := hr
  by_cases h1 : a.val = b.val
  · have h' : a = b := by
      exact Fin.eq_of_val_eq h1
    simp [h1] at hab
    rw [← h'] at hab
    rw [← hab, MonoidHom.map_mul, FreeGroup.lift_apply_of]
    unfold F
    rw [swap_mul_self]
  · by_cases h2 : a.val + 1 = b.val
    · simp [h1, h2] at hab        -- Not sure why h1 is necessary here
      rw [← hab, MonoidHom.map_pow, MonoidHom.map_mul, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of]
      unfold F
      rw [caster_helper a b h2]
      have hab2 : succ_cast n a ≠ succ_cast n b := by
        unfold succ_cast
        simp
        exact Fin.ne_of_val_ne h1
      have hbb' : succ_cast n b ≠ b.succ := by
        apply caster_helper at h2
        rw[←h2]
        simp
        apply Fin.ne_of_val_ne at h1
        exact h1
      exact adj_swap_ord (n + 1) hab2 hbb'
    · by_cases h3 : a.val = b.val + 1
      · simp [h3] at hab        -- whereas here h1 and h2 are not necessary here
        rw [← hab, MonoidHom.map_pow, MonoidHom.map_mul, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of]
        unfold F
        rw[caster_helper b a h3.symm, swap_comm, swap_comm (succ_cast n b) (succ_cast n a)]
        have ha'a : a.succ ≠ succ_cast n a := by
          rw [Fin.ne_iff_vne]
          simp
        have hab2 : succ_cast n a ≠ succ_cast n b := by
          simp
          exact Fin.ne_of_val_ne h1
        exact adj_swap_ord (n + 1) ha'a hab2
      · simp[h1, h2, h3] at hab
        rw [← hab, MonoidHom.map_pow, MonoidHom.map_mul, FreeGroup.lift_apply_of,
          FreeGroup.lift_apply_of]
        unfold F
        have haa' : succ_cast n a ≠ a.succ := by
          rw [Fin.ne_iff_vne]; simp
        have hbb' : succ_cast n b ≠ b.succ := by
          rw [Fin.ne_iff_vne]; simp
        have hab2 : succ_cast n a ≠ succ_cast n b := by
          simp
          exact Fin.ne_of_val_ne h1
        have ha'b' : a.succ ≠ b.succ := by
          simp
          exact Fin.ne_of_val_ne h1
        have hab' : succ_cast n a ≠ b.succ := by
          exact Fin.ne_of_val_ne h3
        have ha'b : a.succ ≠ succ_cast n b := by
          exact Fin.ne_of_val_ne h2
        exact disj_swap_ord (n + 1) haa' hbb' hab2 hab' ha'b ha'b'



abbrev Phi (n : ℕ) : cox_grp n →* sym_grp (n + 1) := PresentedGroup.toGroup (F_resp_rels n)


-- Adjacent transpositions are in the image of Phi
lemma ajd_swap_Phi_img (n : ℕ) : ∀ (i : Fin n), ∃ (x : cox_grp n),
  Phi n x = swap (succ_cast n i) (i.succ)
  := by
  intro i
  use PresentedGroup.of i
  apply PresentedGroup.toGroup.of



lemma Phi_surj (n : ℕ) : Function.Surjective (Phi n) := by
  have hm : Submonoid.closure (Set.range (F n)) ≤ ((Phi n).range).toSubmonoid := by
    rw [Submonoid.closure_le]
    simp
    intro x hx
    rw [Set.mem_range] at hx
    obtain ⟨y, hy⟩ := hx
    simp
    use PresentedGroup.of y
    unfold Phi
    rw [← hy, ← PresentedGroup.toGroup.of (F_resp_rels n)]
    rfl
  have hs : (Set.range fun (i : Fin n) ↦ swap (succ_cast n i) (i.succ)) = Set.range (F n)
    := by
    rfl
  rw[←hs] at hm
  change
  Submonoid.closure
    (Set.range (fun i : Fin n => swap i.castSucc i.succ)) ≤
  (Phi n).range.toSubmonoid at hm
  rw [Perm.mclosure_swap_castSucc_succ] at hm
  exact Function.Surjective.of_comp fun b ↦ hm trivial




-- If f: G → H is a surjective homomorphism between finite groups and |G| ≤ |H| then f is bijective
-- Feel like this proof can be cleaned up
abbrev fin_grp_surj {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H] (f : G →* H)
  (hs : Function.Surjective f) (hgle : Nat.card G ≤ Nat.card H) :
  Function.Bijective f := by
  -- have hd : Nat.card H ∣ Nat.card G := Subgroup.card_dvd_of_surjective hs
  have hhle : Nat.card H ≤ Nat.card G := card_le_card_of_surjective (⇑f) hs
  have he : Nat.card G = Nat.card H := Nat.le_antisymm hgle hhle
  rw [Nat.bijective_iff_surjective_and_card]
  constructor
  · assumption
  · assumption


-- Under same assumptions as above we can conclude G ≅ H.
noncomputable def fin_grp_surj_equiv {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
  (f : G →* H) (hs : Function.Surjective f) (hgle : Nat.card G ≤ Nat.card H) :
  G ≃* H := by
  have hb : Function.Bijective f := fin_grp_surj f hs hgle
  apply MulEquiv.ofBijective f hb


#check Nat.card_perm
#check card_fin

lemma sym_card (n : ℕ) : Nat.card (sym_grp n) = Nat.factorial n := by
  rw [Nat.card_perm, card_fin]


#check cox_grp_card


lemma cox_card_le_sym (n : ℕ) : Nat.card (cox_grp n) ≤ Nat.card (sym_grp (n + 1)) := by
  rw [sym_card (n + 1)]
  exact (cox_grp_card n).2


instance cox_grp_fin (n : ℕ) : Finite (cox_grp n) := (cox_grp_card n).1


noncomputable instance cox_grp_fintype (n : ℕ) : Fintype (cox_grp n) := Fintype.ofFinite (cox_grp n)


-- THE FINAL RESULT!!!
noncomputable def cox_equiv_sym (n : ℕ) : cox_grp n ≃* sym_grp (n + 1) :=
  fin_grp_surj_equiv (Phi n) (Phi_surj n) (cox_card_le_sym n)


-- This equivalence doesn't rely on any sorry's:
#print axioms cox_equiv_sym




/-
#check Phi_surj

lemma C₄_card : Nat.card C₄ ≤ Nat.card S₅ := by
  have hc4 : C₄ = cox_grp 4 := rfl
  rw [hc4]
  rw [S₅_card]
  grw [(cox_grp_card 4).2]

-- lemma C₄_fin_prop : Finite (cox_grp 4) := (cox_grp_card 4).1

instance C₄_fin : Finite C₄ := (cox_grp_card 4).1

noncomputable instance C₄_finty : Fintype C₄ := Fintype.ofFinite C₄

lemma Phi_bij : Function.Bijective Phi := by
  apply fin_grp_surj Phi Phi_surj C₄_card


-- Exquivalence of C₄ and S₅!!
noncomputable def C₄_equiv_S₅ : C₄ ≃* S₅ := fin_grp_surj_equiv Phi Phi_surj C₄_card-/
