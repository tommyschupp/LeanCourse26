coxeter_n.lean
This document defines the desired Coxeter group C_n for arbitrary n as well as the inclusion C_n -> C_{n+1}.
It also proves basic properties about the generators of the Coxeter group and what the inclusion does on generators.


coset_reps.lean
This document sets up the proof bounding the size of C_n. We ultimately want to count left cosets of the image of the inclusion C_n -> C_{n+1}. This document proves the cases necessary for classifying these left cosets.


coset_argument.lean
This document proves that |C_n| ≤ (n+1)!. It does this by bounding the number of left cosets, then using induction.


symmetric_n.lean
This document defines the symmetric group S_n for arbitrary n. Constructs a map C_n → S_{n+1} and shows that it is an isomorphism, providing a presentation for S_n.