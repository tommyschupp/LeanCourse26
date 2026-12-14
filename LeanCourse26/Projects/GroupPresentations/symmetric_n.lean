import LeanCourse26.Projects.GroupPresentations.coset_argument

#click_suggestions

open Equiv    -- Allows us to use swap instead of Equiv.swap to represent transpositions


/-
In this document we define the symmetric group S_n for arbitrary n.
We construct a map C_n → S_{n+1} and show that it is surjective.
Drawing on coset_argument.lean, we show that |C_n| ≤ |S_{n+1}|. Since both groups are finite this
means their sizes are equal, and our surjective map is in fact an isomorphism.
This provides the MulEquiv C_n ≃* S_{n+1}.
Since C_n is a PresentedGroup we ultimately provide a presentation for the symmetric groups.
-/


-- The symmetric group S_n
abbrev sym_grp (n : ℕ) : Type := Equiv.Perm (Fin n)



/-
We now define the map C_n → S_{n+1}. We must start with a map Fin n → S_{n+1}.
This map sends i to the permutation that swaps i and i+1. These permutations are called swaps.
We must then show these swaps satisfy the relations of our Coxeter group. Then the map
Fin n → S_{n+1} will extend to a map C_n → S_{n+1}.
-/


-- The map Fin n → S_{n+1}.
abbrev F (n : ℕ) : Fin n → sym_grp (n + 1) := fun m ↦ swap (m.castSucc) (m.succ)


-- Swaps satisfy first relation of Coxeter group.
lemma swap_order (n : ℕ) (a b : (Fin n)) (h : a ≠ b) : orderOf (swap a b) = 2 := by
  have hs : (swap a b).IsSwap := by
    rwa [Perm.swap_isSwap_iff]
  exact Perm.IsSwap.orderOf hs

-- Helper lemma for working with swaps
lemma disj_swap_comm (n : ℕ) {a b c d : (Fin n)}
  (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
  (hbc : b ≠ c) (hbd : b ≠ d) :
  (swap a b) * (swap c d) = (swap c d) * (swap a b) := by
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


-- Swaps satisfy second relation of Coxeter group
lemma adj_swap_ord_neq (n : ℕ) {a b c : (Fin n)}
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
  ((swap a b) * (swap b c)) ^ 3 = 1 := by
  have h3 : Perm.IsThreeCycle (swap a b * swap b c) := by
    rw [swap_comm]
    exact Perm.isThreeCycle_swap_mul_swap_same hab.symm hbc hac
  have ho : orderOf ((swap a b) * (swap b c)) = 3 := by
    exact Perm.IsThreeCycle.orderOf h3
  rw [← ho, pow_orderOf_eq_one]


-- Swaps satisfy third relation of Coxeter group
lemma disj_swap_ord (n : ℕ) {a b c d : (Fin n)}
  (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
  (hbc : b ≠ c) (hbd : b ≠ d) :
  ((swap a b) * (swap c d)) ^ 2 = 1 := by
  rw [sq, mul_assoc, ← mul_assoc (swap c d) (swap a b) (swap c d)]
  rw [(disj_swap_comm n) hcd hab hac.symm hbc.symm had.symm hbd.symm, mul_swap_mul_self,
    swap_mul_self]


-- These are the minimal assumptions we need for later
lemma adj_swap_ord (n : ℕ) {a b c : (Fin n)}
  (hab : a ≠ b) (hbc : b ≠ c) :
  ((swap a b) * (swap b c)) ^ 3 = 1 := by
  by_cases hac : a = c
  · rw[hac, swap_comm, swap_mul_self]
    simp
  · exact adj_swap_ord_neq n hab hac hbc


-- Helper lemma
lemma caster_val {n : ℕ} (a : Fin n) : a.val = (a.castSucc).val := rfl


-- Helper lemma
lemma caster_helper {n : ℕ} (a b : Fin n) (ha : a.val + 1 = b.val) :
    a.succ  = b.castSucc := by
  ext
  rw [← caster_val]
  simp
  assumption


-- The map Fin n → S_{n+1} respects the relations of the Coxeter group.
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
      have hab2 : a.castSucc ≠ b.castSucc := by
        -- unfold succ_cast
        simp
        exact Fin.ne_of_val_ne h1
      have hbb' : b.castSucc ≠ b.succ := by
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
        rw[caster_helper b a h3.symm, swap_comm, swap_comm (b.castSucc) (a.castSucc)]
        have ha'a : a.succ ≠ a.castSucc := by
          rw [Fin.ne_iff_vne]
          simp
        have hab2 : a.castSucc ≠ b.castSucc := by
          simp
          exact Fin.ne_of_val_ne h1
        exact adj_swap_ord (n + 1) ha'a hab2
      · simp[h1, h2, h3] at hab
        rw [← hab, MonoidHom.map_pow, MonoidHom.map_mul, FreeGroup.lift_apply_of,
          FreeGroup.lift_apply_of]
        unfold F
        have haa' : a.castSucc ≠ a.succ := by
          rw [Fin.ne_iff_vne]; simp
        have hbb' : b.castSucc ≠ b.succ := by
          rw [Fin.ne_iff_vne]; simp
        have hab2 : a.castSucc ≠ b.castSucc := by
          simp
          exact Fin.ne_of_val_ne h1
        have ha'b' : a.succ ≠ b.succ := by
          simp
          exact Fin.ne_of_val_ne h1
        have hab' : a.castSucc ≠ b.succ := by
          exact Fin.ne_of_val_ne h3
        have ha'b : a.succ ≠ b.castSucc := by
          exact Fin.ne_of_val_ne h2
        exact disj_swap_ord (n + 1) haa' hbb' hab2 hab' ha'b ha'b'


-- The map C_n → S_{n+1} extending F
abbrev Phi (n : ℕ) : cox_grp n →* sym_grp (n + 1) := PresentedGroup.toGroup (F_resp_rels n)


-- Adjacent transpositions are in the image of Phi. Used to prove Phi is surjective.
lemma ajd_swap_Phi_img (n : ℕ) : ∀ (i : Fin n), ∃ (x : cox_grp n),
  Phi n x = swap (i.castSucc) (i.succ)
  := by
  intro i
  use PresentedGroup.of i
  apply PresentedGroup.toGroup.of


-- Phi map from C_n → S_{n+1} is surjective.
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
  have hs : (Set.range fun (i : Fin n) ↦ swap (i.castSucc) (i.succ)) = Set.range (F n)
    := by
    rfl
  rw[←hs] at hm
  change
  Submonoid.closure
    (Set.range (fun i : Fin n => swap i.castSucc i.succ)) ≤
  (Phi n).range.toSubmonoid at hm
  rw [Perm.mclosure_swap_castSucc_succ] at hm
  exact Function.Surjective.of_comp fun b ↦ hm trivial



/-
Now we show that Phi is an isomorphism. This follwos from the fact that Phi is surjective and
|C_n| ≤ |S_{n+1}|.
-/


-- If f: G → H is a surjective homomorphism between finite groups and |G| ≤ |H| then f is bijective.
abbrev fin_grp_surj {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H] (f : G →* H)
  (hs : Function.Surjective f) (hgle : Nat.card G ≤ Nat.card H) :
  Function.Bijective f := by
  have hhle : Nat.card H ≤ Nat.card G := Nat.card_le_card_of_surjective (⇑f) hs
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


-- |S_n| = n!.
lemma sym_card (n : ℕ) : Nat.card (sym_grp n) = Nat.factorial n := by
  rw [Nat.card_perm, Nat.card_fin]


-- |C_n| ≤ |S_{n+1}|.
lemma cox_card_le_sym (n : ℕ) : Nat.card (cox_grp n) ≤ Nat.card (sym_grp (n + 1)) := by
  rw [sym_card (n + 1)]
  exact (cox_grp_card n).2


-- C_n is a finite group.
instance cox_grp_fin (n : ℕ) : Finite (cox_grp n) := (cox_grp_card n).1


-- C_n is a Fintype, necessary for applying fin_grp_surj_equiv.
noncomputable instance cox_grp_fintype (n : ℕ) : Fintype (cox_grp n) := Fintype.ofFinite (cox_grp n)


-- The isomorphism C_n ≅ S_{n+1}. This provides a presentation for the symmetric groups!
noncomputable def cox_equiv_sym (n : ℕ) : cox_grp n ≃* sym_grp (n + 1) :=
  fin_grp_surj_equiv (Phi n) (Phi_surj n) (cox_card_le_sym n)


-- This equivalence doesn't rely on any sorry's
#print axioms cox_equiv_sym
