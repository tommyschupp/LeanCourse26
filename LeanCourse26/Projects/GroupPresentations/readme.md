At this point, we have 7 relevant files to the project.

integers.lean - This was a test-case we did to learn how to make a PresentedGroup. In this file, we formalize the (obvious) fact that the integers are isomorphic to the PresentedGroup with one generator & no relations.

int_mod_n.lean - This uses integers.lean to formalize another test-case, the integers modulo n. In this file, we show that ZMod n (the usual way to write the integers mod n in lean) is isomorphic to the PresentedGroup with one generator x and relation x^n = 1.

dihedral.lean - This is a work-in-progress to formalize the dihedral groups D_{2n} as a PresentedGroup. We will try to finish this before the project due-date.



The remaining 4 files all are for the main project focus, which was to formalize the symmetric group of n objects as a PresentedGroup in lean. We describe them below.

coxeter_n.lean
This document defines the desired Coxeter group C_n for arbitrary n as well as the inclusion C_n -> C_{n+1}.
It also proves basic properties about the generators of the Coxeter group and what the inclusion does on generators.


coset_reps.lean
This document sets up the proof bounding the size of C_n. We ultimately want to count left cosets of the image of the inclusion C_n -> C_{n+1}. This document proves the cases necessary for classifying these left cosets.


coset_argument.lean
This document proves that |C_n| ≤ (n+1)!. It does this by bounding the number of left cosets, then using induction.


symmetric_n.lean
This document defines the symmetric group S_n for arbitrary n. Constructs a map C_n → S_{n+1} and shows that it is an isomorphism, providing a presentation for S_n.