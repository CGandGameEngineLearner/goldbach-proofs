import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr10p4373 : Nat.Prime 4373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

private lemma pr10p4861 : Nat.Prime 4861 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5]}])

private lemma pr10p6701 : Nat.Prime 6701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,67]}])

private lemma pr10p11839 : Nat.Prime 11839 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1973]},
    .lucas {root := 2, primeFactors := [2,17,29]}])

private lemma pr10p45439 : Nat.Prime 45439 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7573]},
    .lucas {root := 2, primeFactors := [2,3,631]}])

private lemma pr10p81761 : Nat.Prime 81761 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,5,7,73]}])

private lemma pr10p483061 : Nat.Prime 483061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,83,97]}])

private lemma pr10p861929 : Nat.Prime 861929 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,107741]},
    .lucas {root := 3, primeFactors := [2,5,5387]},
    .lucas {root := 2, primeFactors := [2,2693]},
    .lucas {root := 2, primeFactors := [2,673]}])

private lemma pr10p2747021 : Nat.Prime 2747021 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,19,7229]},
    .lucas {root := 2, primeFactors := [2,13,139]}])

private lemma pr10p3763327 : Nat.Prime 3763327 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,89603]},
    .lucas {root := 2, primeFactors := [2,71,631]}])

private lemma pr10p5745599 : Nat.Prime 5745599 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,113,25423]},
    .lucas {root := 3, primeFactors := [2,3,19,223]}])

private lemma pr10p8227321 : Nat.Prime 8227321 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,3,5,17,37,109]}])

private lemma pr10p25548412817 : Nat.Prime 25548412817 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,199,8023999]},
    .lucas {root := 6, primeFactors := [2,3,1337333]},
    .lucas {root := 2, primeFactors := [2,334333]},
    .lucas {root := 2, primeFactors := [2,3,37,251]}])

private lemma pr10p26045869777 : Nat.Prime 26045869777 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,542622287]},
    .lucas {root := 7, primeFactors := [2,17,73,218623]},
    .lucas {root := 5, primeFactors := [2,3,83,439]}])

private lemma pr10p32099073229 : Nat.Prime 32099073229 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,297213641]},
    .lucas {root := 3, primeFactors := [2,5,7430341]},
    .lucas {root := 2, primeFactors := [2,3,5,37,3347]},
    .lucas {root := 2, primeFactors := [2,7,239]}])

private lemma pr10p32191623029 : Nat.Prime 32191623029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,43,11009447]},
    .lucas {root := 5, primeFactors := [2,7,643,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

private lemma pr10p33019438579 : Nat.Prime 33019438579 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,786177109]},
    .lucas {root := 2, primeFactors := [2,3,701,31153]},
    .lucas {root := 10, primeFactors := [2,3,11,59]}])

private lemma pr10p39072642031 : Nat.Prime 39072642031 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,59,677,3623]},
    .lucas {root := 5, primeFactors := [2,1811]},
    .lucas {root := 6, primeFactors := [2,5,181]}])

private lemma pr10p42997540259 : Nat.Prime 42997540259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,29,139,313727]},
    .lucas {root := 7, primeFactors := [2,7,22409]},
    .lucas {root := 3, primeFactors := [2,2801]},
    .lucas {root := 3, primeFactors := [2,5,7]}])

private lemma pr10p43494997219 : Nat.Prime 43494997219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7249166203]},
    .lucas {root := 2, primeFactors := [2,3,181,6675107]},
    .lucas {root := 5, primeFactors := [2,23,31,151]}])

private lemma pr10p43825355809 : Nat.Prime 43825355809 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,13,2701267]},
    .lucas {root := 2, primeFactors := [2,3,17,71,373]}])

private lemma pr10p43917905609 : Nat.Prime 43917905609 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2213,2480677]},
    .lucas {root := 2, primeFactors := [2,7,79]},
    .lucas {root := 2, primeFactors := [2,3,11,18793]},
    .lucas {root := 5, primeFactors := [2,3,29]}])

private lemma pr10p49971109061 : Nat.Prime 49971109061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,31,80598563]},
    .lucas {root := 2, primeFactors := [2,11,191,19181]},
    .lucas {root := 2, primeFactors := [2,5,7,137]}])

private lemma pr10p50468566021 : Nat.Prime 50468566021 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,29,29004923]},
    .lucas {root := 2, primeFactors := [2,47,89,3467]},
    .lucas {root := 2, primeFactors := [2,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

private lemma pr10p50798924611 : Nat.Prime 50798924611 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,401,719,839]}])

private lemma pr10p50891474411 : Nat.Prime 50891474411 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,191,313,12161]},
    .lucas {root := 3, primeFactors := [2,5,19]}])

private lemma pr10p56944677863 : Nat.Prime 56944677863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,41,43,3181,5077]},
    .lucas {root := 7, primeFactors := [2,3,5,53]},
    .lucas {root := 2, primeFactors := [2,3,47]}])

private lemma pr10p57442134823 : Nat.Prime 57442134823 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,9573689137]},
    .lucas {root := 5, primeFactors := [2,3,11,1453,12479]},
    .lucas {root := 2, primeFactors := [2,3,11]},
    .lucas {root := 23, primeFactors := [2,17,367]}])

private lemma pr10p57772493413 : Nat.Prime 57772493413 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,467,542587]},
    .lucas {root := 2, primeFactors := [2,3,11,8221]},
    .lucas {root := 2, primeFactors := [2,3,5,137]}])

private lemma pr10p57865043213 : Nat.Prime 57865043213 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,628967861]},
    .lucas {root := 2, primeFactors := [2,5,67,469379]},
    .lucas {root := 2, primeFactors := [2,7,13,2579]},
    .lucas {root := 2, primeFactors := [2,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

lemma mem2188933758 : 2188933758 ∈ A := by
  refine prColumn 2188933758 4373 0 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr10p57865043213 pr10p4373 pr10p5745599
  · exact prZero (by decide) pr10p50891474411 pr10p32099073229
  · exact prZero (by decide) pr10p43917905609 pr10p39072642031

lemma mem2235208658 : 2235208658 ∈ A := by
  refine prColumn 2235208658 6701 0 45439 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr10p57772493413 pr10p6701 pr10p3763327
  · exact prZero (by decide) pr10p50798924611 pr10p32191623029
  · exact prTwo (by decide) (by decide) pr10p43825355809 pr10p45439 pr10p861929

lemma mem2400387953 : 2400387953 ∈ A := by
  refine prColumn 2400387953 0 11839 81761 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr10p57442134823 pr10p25548412817
  · exact prTwo (by decide) (by decide) pr10p50468566021 pr10p11839 pr10p2747021
  · exact prTwo (by decide) (by decide) pr10p43494997219 pr10p81761 pr10p483061

lemma mem2649116433 : 2649116433 ∈ A := by
  refine prColumn 2649116433 0 0 4861 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr10p56944677863 pr10p26045869777
  · exact prZero (by decide) pr10p49971109061 pr10p33019438579
  · exact prTwo (by decide) (by decide) pr10p42997540259 pr10p4861 pr10p8227321

end JDN
end
