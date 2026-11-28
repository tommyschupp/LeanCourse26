import LeanCourse26.Projects.GroupPresentations.coset_reps

#check cox_grp              -- The coxeter group C_n with generators s_0, ..., s_{n-1}
#check gen                  -- gen i = s_i
#check coset_rep            -- coset_rep h i = s_{n-i-1} * s_{n-i} * ... * s_{n-1}
#check coset_case_1         -- j < n - i - 2 then Commute s_j (coset_rep h i)
#check coset_case_2         -- coset_rep h (i + 1) = s_{n-i-2} * coset_rep h i
#check coset_case_3         -- s_{n-j-1} * coset_rep h j = coset_rep h (j-1)
#check coset_case_4         -- j > n-i-1 then s_j * coset_rep h i = coset_rep h i * s_{j-1}

#check leftCoset_mem_leftCoset  -- if a ∈ H ≤ G then aH = H
#check cox_incl_img             -- the image of the inclusion C_n → C_{n+1}
#check cox_incl                 -- the map C_n → C_{n+1}

#check FreeGroup.induction_on       -- how you prove something about every element of a free group
#check PresentedGroup.induction_on  -- same for presented groups, relies on free group induction


/-
Let H be the image of the map C_n → C_{n+1} given by s_i ↦ s_i. Let P_i denote the product
s_{n-i-1} * ... * s_{n-1}, denoted by coset_rep h i above. The goal of this document is to show that
H has at most n+1 left cosets in C_{n+1}. This will allow us to inductively show |C_n| ≤ (n+1)!
which will complete the isomorphism C_n ≅ S_{n+1}.

The strategy will be to show that every left coset is of the form P_i • H for some i. This will be
done by induction on word length. Most likely we will need to use the lemmas FreeGroup.induction_on
and PresentedGroup.induction_on. A baby case of such a strategy was used in integers.lean. Looking
over what we need it doesn't look like it will be too bad.

I hope that the above coset cases were the hard part, hopefully the rest of this won't be too bad.

I think the statement we will want to prove at each step of the FreeGroup.induction_on proof is
x • H ∈ {P_i • H | i ∈ Fin n} where H ≤ C_{n+1}
-/
