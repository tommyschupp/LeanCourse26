import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.SetTheory.Cardinal.Finite

#click_suggestions


#check DihedralGroup.nat_card   -- D_{2n} has cardinality 2n
/-
importantly, if n = 0 then D_0 is actually free group on one gen
Nat.card of infinite things is 0, so might need to so a special case for this
-/


-- If f: G → H is a surjective homomorphism between finite groups and |G| ≤ |H| then f is bijective
-- Feel like this proof can be cleaned up
abbrev fin_grp_surj {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H] (f : G →* H)
  (hs : Function.Surjective f) (hgle : Nat.card G ≤ Nat.card H) :
  Function.Bijective f := by
  -- have hd : Nat.card H ∣ Nat.card G := Subgroup.card_dvd_of_surjective hs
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



-- Constructing map from presented group to dihedral group

-- Pretty sure this is the correct type since Fin 1 has two elements, one for each generator.
abbrev d2n_rels (n : ℕ) : Set (FreeGroup (Fin 1)) := sorry

abbrev d2n_pres (n : ℕ) : Type := PresentedGroup (d2n_rels n)


-- Map sending 0 ↦ r, 1 ↦ s
abbrev F (n : ℕ) : (Fin 1) → (DihedralGroup n) := sorry

-- This map respects the relations on the presented group
lemma F_resp_rels (n : ℕ) : ∀ r ∈ (d2n_rels n), (FreeGroup.lift (F n)) r = 1 := sorry

-- The lift of that map to a map from presented group to dihedral group
abbrev Phi (n : ℕ) : (d2n_pres n) →* (DihedralGroup n) := PresentedGroup.toGroup (F_resp_rels n)


lemma Phi_surj (n : ℕ) : Function.Surjective (Phi n) := by sorry




-- Bounding size of presented group

-- Set map we will use to bound the size
abbrev pres_map (n : ℕ) : (Fin n) × (Fin 1) → (d2n_pres n) := sorry


lemma size_bd (n : ℕ) : Nat.card ((Fin n) × (Fin 1)) = 2 * n := sorry

-- The above set map is surjective
lemma pres_map_surj (n : ℕ) : Function.Surjective (pres_map n) := sorry

-- The presented group is finite (Nat.card ≠ 0) and of size at most 2n
lemma d2n_pres_card (n : ℕ) : (Nat.card (d2n_pres n) ≠ 0) ∧ (Nat.card (d2n_pres n) ≤ 2 * n) := by
  constructor
  · sorry
  · rw [← size_bd]
    apply Nat.card_le_card_of_surjective
    exact pres_map_surj n




-- Finding the equivalence

lemma pres_le_dih (n : ℕ) : Nat.card (d2n_pres n) ≤ Nat.card (DihedralGroup n) := by
  rw [DihedralGroup.nat_card]
  exact (d2n_pres_card n).2


instance pres_fin (n : ℕ) : Finite (d2n_pres n) := Nat.finite_of_card_ne_zero (d2n_pres_card n).1

-- DihedralGroup.nat_card will be useful here
instance dih_fin (n : ℕ) : Finite (DihedralGroup n) := sorry


noncomputable instance dih_fintype (n : ℕ) : Fintype (DihedralGroup n) :=
  Fintype.ofFinite (DihedralGroup n)

noncomputable instance pres_fintype (n : ℕ) : Fintype (d2n_pres n) := Fintype.ofFinite (d2n_pres n)

noncomputable def dihedral_pres (n : ℕ) : d2n_pres n ≃* (DihedralGroup n) :=
  fin_grp_surj_equiv (Phi n) (Phi_surj n) (pres_le_dih n)



#print axioms dihedral_pres
