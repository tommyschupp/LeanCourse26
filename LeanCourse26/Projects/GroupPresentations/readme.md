At this point, we have 6 relevant files to the project.

integers.lean - This was a test-case we did to learn how to make a PresentedGroup. In this file, we formalize the (obvious) fact that the integers are isomorphic to the PresentedGroup with one generator & no relations.

int_mod_n.lean - This uses integers.lean to formalize another test-case, the integers modulo n. In this file, we show that ZMod n (the usual way to write the integers mod n in lean) is isomorphic to the PresentedGroup with one generator x and relation x^n = 1.

dihedral.lean - This is a work-in-progress to formalize the dihedral groups D_{2n} as a PresentedGroup. We will try to finish this before the project due-date.

The remaining 3 files all are for the main project focus, which was to formalize the symmetric group of n objects as a PresentedGroup in lean. We describe them below.

coset_reps.lean - The main step in the proof involves counting cosets of a subgroup of a Coxeter group. This file contains proofs of the various cases involved in the the main step.

coset_argument.lean - This puts the cases covered in coset_reps.lean together into a proof of the main step.

arb_coxeter.lean - This file defines the relevant coxeter group as a PresentedGroup & shows that it is isomorphic to the symmetric group.
