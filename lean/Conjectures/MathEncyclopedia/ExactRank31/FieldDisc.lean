import Mathlib
import Conjectures.MathEncyclopedia.ExactRank31.Defs
import Conjectures.MathEncyclopedia.ExactRank31.TrivialECPP
import Conjectures.MathEncyclopedia.ExactRank28.Ideals
import Conjectures.MathEncyclopedia.ExactRank28.Upper

namespace Conjectures.MathEncyclopedia.ExactRank31

open Polynomial NumberField WeierstrassCurve WeierstrassCurve.Affine
open scoped Matrix

def p23 : ℕ := 18145679437533309132469

def p27 : ℕ := 767028866604834801397681553

def p80 : ℕ :=
  30580600452196904409276223329355584892025407195996968868775951126238056443210297

def rem31 : ℕ := 632881 * 966509 * p23 * p27 * p80

theorem prime_7547 : Nat.Prime 7547 := by norm_num

theorem prime_632881 : Nat.Prime 632881 :=
  prime_of_cert 632881 11 [(2, 4), (3, 3), (5, 1), (293, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 293)])
    (by decide +kernel) (by decide +kernel)

theorem prime_966509 : Nat.Prime 966509 :=
  prime_of_cert 966509 2 [(2, 2), (47, 1), (53, 1), (97, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 47),
        (by norm_num : Nat.Prime 53),
        (by norm_num : Nat.Prime 97)])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_1883017 : Nat.Prime 1883017 :=
  prime_of_cert 1883017 17 [(2, 3), (3, 2), (26153, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 26153)])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_12416614099 : Nat.Prime 12416614099 :=
  prime_of_cert 12416614099 3 [(2, 1), (3, 1), (7, 1), (157, 1), (1883017, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 157),
        prime_aux_1883017])
    (by decide +kernel) (by decide +kernel)

theorem prime_p23 : Nat.Prime p23 :=
  prime_of_cert 18145679437533309132469 2 [(2, 2), (3, 1), (2437, 1), (3041, 1), (16433, 1), (12416614099, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 2437),
        (by norm_num : Nat.Prime 3041),
        (by norm_num : Nat.Prime 16433),
        prime_aux_12416614099])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_253109 : Nat.Prime 253109 :=
  prime_of_cert 253109 2 [(2, 2), (63277, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 63277)])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_2220641263 : Nat.Prime 2220641263 :=
  prime_of_cert 2220641263 5 [(2, 1), (3, 2), (7, 1), (41, 1), (83, 1), (5179, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 41),
        (by norm_num : Nat.Prime 83),
        (by norm_num : Nat.Prime 5179)])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_7868900052113339 : Nat.Prime 7868900052113339 :=
  prime_of_cert 7868900052113339 2 [(2, 1), (7, 1), (253109, 1), (2220641263, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 7),
        prime_aux_253109,
        prime_aux_2220641263])
    (by decide +kernel) (by decide +kernel)

theorem prime_p27 : Nat.Prime p27 :=
  prime_of_cert 767028866604834801397681553 3 [(2, 4), (7, 3), (1553, 1), (11437, 1), (7868900052113339, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 1553),
        (by norm_num : Nat.Prime 11437),
        prime_aux_7868900052113339])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_190607671 : Nat.Prime 190607671 :=
  prime_of_cert 190607671 7 [(2, 1), (3, 2), (5, 1), (11, 2), (23, 1), (761, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 11),
        (by norm_num : Nat.Prime 23),
        (by norm_num : Nat.Prime 761)])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_1790561 : Nat.Prime 1790561 :=
  prime_of_cert 1790561 3 [(2, 5), (5, 1), (19, 2), (31, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 19),
        (by norm_num : Nat.Prime 31)])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_8753449 : Nat.Prime 8753449 :=
  prime_of_cert 8753449 21 [(2, 3), (3, 1), (11, 1), (71, 1), (467, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 11),
        (by norm_num : Nat.Prime 71),
        (by norm_num : Nat.Prime 467)])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_507700043 : Nat.Prime 507700043 :=
  prime_of_cert 507700043 5 [(2, 1), (29, 1), (8753449, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 29),
        prime_aux_8753449])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_9309612271 : Nat.Prime 9309612271 :=
  prime_of_cert 9309612271 3 [(2, 1), (3, 1), (5, 1), (7, 1), (577, 1), (76831, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 577),
        (by norm_num : Nat.Prime 76831)])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_318761124159041 : Nat.Prime 318761124159041 :=
  prime_of_cert 318761124159041 3 [(2, 6), (5, 1), (107, 1), (9309612271, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 107),
        prime_aux_9309612271])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_1946132289478654931101477619744789 : Nat.Prime 1946132289478654931101477619744789 :=
  prime_of_cert 1946132289478654931101477619744789 2 [(2, 2), (23, 1), (73, 1), (1790561, 1), (507700043, 1), (318761124159041, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 23),
        (by norm_num : Nat.Prime 73),
        prime_aux_1790561,
        prime_aux_507700043,
        prime_aux_318761124159041])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_563098674109933966916215696684913969736804043 : Nat.Prime 563098674109933966916215696684913969736804043 :=
  prime_of_cert 563098674109933966916215696684913969736804043 12 [(2, 1), (3, 1), (11, 1), (23, 1), (190607671, 1), (1946132289478654931101477619744789, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 11),
        (by norm_num : Nat.Prime 23),
        prime_aux_190607671,
        prime_aux_1946132289478654931101477619744789])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_4388331577494751632027981507953724590329345479042913 : Nat.Prime 4388331577494751632027981507953724590329345479042913 :=
  prime_of_cert 4388331577494751632027981507953724590329345479042913 13 [(2, 5), (3, 1), (7, 1), (11597, 1), (563098674109933966916215696684913969736804043, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 11597),
        prime_aux_563098674109933966916215696684913969736804043])
    (by decide +kernel) (by decide +kernel)

theorem prime_aux_2227560919943046394539964875768684102210419954035929876231883429 : Nat.Prime 2227560919943046394539964875768684102210419954035929876231883429 :=
  prime_of_ecppCheck
    2227560919943046394539964875768684102210419954035929876231883429
    4388331577494751632027981507953724590329345479042913
    0
    1
    1917098113333348544394650675108110475720461138259795739118146368
    892576404997918376668008943501045158820914773580002749376989890
    prime_aux_4388331577494751632027981507953724590329345479042913 (by decide +kernel)

theorem prime_p80 : Nat.Prime p80 :=
  prime_of_ecppCheck
    p80
    2227560919943046394539964875768684102210419954035929876231883429
    0
    10
    3363902359854123139574429138210788935976538692886173964919589736002194724612187
    27366249271443866876575975479064908684369688316896847971191543065278062620327918
    prime_aux_2227560919943046394539964875768684102210419954035929876231883429 (by decide +kernel)

theorem squarefree_rem31 : Squarefree rem31 := by
  unfold rem31
  have h1 : Squarefree (632881 * 966509 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨prime_632881.prime.irreducible.squarefree, prime_966509.prime.irreducible.squarefree⟩
  have h2 : Squarefree (632881 * 966509 * p23 : ℕ) :=
    (Nat.squarefree_mul (by unfold p23; norm_num)).mpr
      ⟨h1, prime_p23.prime.irreducible.squarefree⟩
  have h3 : Squarefree (632881 * 966509 * p23 * p27 : ℕ) :=
    (Nat.squarefree_mul (by unfold p23 p27; norm_num)).mpr
      ⟨h2, prime_p27.prime.irreducible.squarefree⟩
  have hc : Nat.Coprime (632881 * 966509 * p23 * p27) p80 := by
    unfold p23 p27 p80
    norm_num
  exact (Nat.squarefree_mul hc).mpr ⟨h3, prime_p80.prime.irreducible.squarefree⟩

theorem squarefree_rem31_int : Squarefree (rem31 : ℤ) :=
  Int.squarefree_natCast.mpr squarefree_rem31

theorem squarefree_cofactor31_nat : Squarefree (7547 * rem31 : ℕ) := by
  have hc : Nat.Coprime 7547 rem31 := by unfold rem31 p23 p27 p80; norm_num
  exact (Nat.squarefree_mul hc).mpr ⟨prime_7547.prime.irreducible.squarefree, squarefree_rem31⟩

theorem squarefree_cofactor31_int :
    Squarefree (7547 * 632881 * 966509 * (p23 : ℤ) * (p27 : ℤ) * (p80 : ℤ)) := by
  have h := Int.squarefree_natCast.mpr squarefree_cofactor31_nat
  convert h using 1
  unfold rem31
  push_cast
  ring

def sqfDK0 : ℕ := 13 * 29 * 7547 * rem31

theorem squarefree_sqfDK0 : Squarefree sqfDK0 := by
  unfold sqfDK0
  have h1329 : Squarefree (13 * 29 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨(by norm_num : Nat.Prime 13).prime.irreducible.squarefree,
       (by norm_num : Nat.Prime 29).prime.irreducible.squarefree⟩
  have h7547 : Squarefree (13 * 29 * 7547 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨h1329, prime_7547.prime.irreducible.squarefree⟩
  have hc : Nat.Coprime (13 * 29 * 7547) rem31 := by
    unfold rem31 p23 p27 p80
    norm_num
  exact (Nat.squarefree_mul hc).mpr ⟨h7547, squarefree_rem31⟩

def I31 : ℤ := 9923258571576383661788160

def dK0 : ℤ :=
  148151006937477335436888985219857355877893619411164996244607656867074308087083576658270682361256762502621989271112905529033440639729791702026879115800

theorem discG_factorisation :
    discG = (2 ^ 23 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2) *
      (7547 * 632881 * 966509 * (p23 : ℤ) * (p27 : ℤ) * (p80 : ℤ)) := by
  unfold discG p23 p27 p80
  norm_num

theorem dK0_factorisation :
    dK0 = 2 ^ 3 * 5 ^ 2 * 13 * 29 * 7547 * 632881 * 966509 * (p23 : ℤ) * (p27 : ℤ) * (p80 : ℤ) := by
  unfold dK0 p23 p27 p80
  norm_num

theorem dK0_eq_200_mul_sqfDK0 : dK0 = 200 * (sqfDK0 : ℤ) := by
  unfold dK0 sqfDK0 rem31 p23 p27 p80
  norm_num

theorem discG_eq_dK0_mul_sq : discG = dK0 * I31 ^ 2 := by
  unfold discG dK0 I31
  norm_num

theorem dK0_pos : 0 < dK0 := by
  unfold dK0
  norm_num

noncomputable section

theorem exists_eq_discr_mul_sq_of_isIntegral {F : Type*} [Field F] [NumberField F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F) (hv : ∀ i, IsIntegral ℤ (v i))
    (hcard : Fintype.card ι = Module.finrank ℚ F) {d : ℤ}
    (hd : Algebra.discr ℚ v = (d : ℚ)) : ∃ q : ℤ, d = NumberField.discr F * q ^ 2 := by
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card ι := by
    rw [hcard, Module.finrank_eq_card_basis (integralBasis F)]
  let b := (integralBasis F).reindex (Fintype.equivOfCardEq hc)
  have hP (i j : ι) : IsIntegral ℤ (b.toMatrix v i j) := by
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply,
      ← IsIntegralClosure.algebraMap_mk' (𝓞 F) (v j) (hv j), integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hP)
  rw [eq_intCast (algebraMap ℤ ℚ)] at hq
  have key : Algebra.discr ℚ v = (b.toMatrix v).det ^ 2 * Algebra.discr ℚ b := by
    nth_rw 1 [← b.toMatrix_map_vecMul v]
    rw [Algebra.discr_of_matrix_vecMul]
  have hb : Algebra.discr ℚ ⇑b = (NumberField.discr F : ℚ) := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← coe_discr]
  refine ⟨q, ?_⟩
  have h : (d : ℚ) = ((NumberField.discr F * q ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [← hd, key, hb, ← hq]
    ring
  exact_mod_cast h

def ω₃ : K :=
  (θ ^ 2 + 7160861343195456682078705 * θ + 9820877714026571078386500) / 9923258571576383661788160

theorem isIntegral_ω₃ : IsIntegral ℤ ω₃ := by
  refine ⟨X ^ 3
    - 4142922222080456420281588394163524765216200 * X ^ 2
    + 4290951142376063701890345827352587747822469119254222537530033239873281226276071984730 * X
    - 1316267558930395445823949883536723241383286190054744795583866079577266278950920305075086250896164490590918112914183678393118160,
    by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  unfold ω₃
  linear_combination ((1 / 977153796928795437379191749723555609492166338671519488180701772430442496000 : K) * θ ^ 3
    + (2148258402958637004623611 / 97715379692879543737919174972355560949216633867151948818070177243044249600 : K) * θ ^ 2
    - (3011816003782722856948711596606510792847201092975015716941093783 / 143172717498724606209405384574879942782734994677145712553948977645486080 : K) * θ
    - (19019878417632080630295781755614526234162674549171056934380967211116091212368505327330126663 / 518223506561281494626407594488409933482224278175251243517167534080 : K)) * θ_rel

def ωv : Fin 3 → K := ![1, θ, ω₃]

theorem isIntegral_ωv (i : Fin 3) : IsIntegral ℤ (ωv i) := by
  fin_cases i
  · exact isIntegral_one
  · exact isIntegral_θ
  · exact isIntegral_ω₃

private def Pω : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 9820877714026571078386500 / 9923258571576383661788160;
     0, 1, 7160861343195456682078705 / 9923258571576383661788160;
     0, 0, 1 / 9923258571576383661788160]

private lemma det_Pω : Pω.det = 1 / 9923258571576383661788160 := by
  unfold Pω
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  norm_num

private lemma discr_pow_θ : Algebra.discr ℚ (fun i : Fin 3 => θ ^ (i : ℕ)) = (discG : ℚ) := by
  have hdim : (AdjoinRoot.powerBasis E.f_ne_zero).dim = 3 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_f]
  have h : Algebra.discr ℚ ((AdjoinRoot.powerBasis E.f_ne_zero).basis ∘ (finCongr hdim).symm) =
      Algebra.discr ℚ (AdjoinRoot.powerBasis E.f_ne_zero).basis :=
    Algebra.discr_reindex ℚ _ (finCongr hdim)
  rw [discr_powerBasis] at h
  rw [← h]
  congr 1
  funext i
  simp [PowerBasis.coe_basis]

theorem discr_ωv : Algebra.discr ℚ ωv = (dK0 : ℚ) := by
  have hω : ωv = (fun i : Fin 3 => θ ^ (i : ℕ)) ᵥ* Pω.map (algebraMap ℚ K) := by
    funext j
    fin_cases j
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three, ω₃]
      ring
  rw [hω, Algebra.discr_of_matrix_vecMul, discr_pow_θ, det_Pω]
  unfold discG dK0
  norm_num

theorem exists_discr_mul_sq_eq_dK0 : ∃ q : ℤ, NumberField.discr K * q ^ 2 = dK0 := by
  obtain ⟨q, hq⟩ := exists_eq_discr_mul_sq_of_isIntegral ωv isIntegral_ωv
    (by rw [finrank_K, Fintype.card_fin]) discr_ωv
  exact ⟨q, hq.symm⟩

theorem discr_pos : 0 < NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have h := dK0_pos
  rw [← hq] at h
  by_contra hd
  exact absurd h (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hd) (sq_nonneg q)))

theorem abs_discr_le_abs_dK0 : |NumberField.discr K| ≤ |dK0| := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h := dK0_pos
    rw [← hq] at h
    simp at h
  have h1 : 1 ≤ q ^ 2 := by
    have : 0 < q ^ 2 := by positivity
    linarith
  rw [abs_of_pos discr_pos, abs_of_pos dK0_pos, ← hq]
  nlinarith [discr_pos]

theorem abs_discr_real_le_abs_dK0_real : |(NumberField.discr K : ℝ)| ≤ |(dK0 : ℝ)| := by
  exact_mod_cast abs_discr_le_abs_dK0

theorem sqfDK0_dvd_discr_natAbs : sqfDK0 ∣ (NumberField.discr K).natAbs := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  rw [dK0_eq_200_mul_sqfDK0] at hq
  have hnat : (NumberField.discr K).natAbs * q.natAbs ^ 2 = 200 * sqfDK0 := by
    have h := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hcop200 : Nat.Coprime sqfDK0 200 := by
    unfold sqfDK0 rem31 p23 p27 p80
    norm_num
  have hcopq : Nat.Coprime sqfDK0 q.natAbs := by
    by_contra hnc
    set g := Nat.gcd sqfDK0 q.natAbs
    have hg1 : g ≠ 1 := hnc
    have hrp : g.minFac.Prime := Nat.minFac_prime hg1
    have hro : g.minFac ∣ sqfDK0 := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
    have hrq : g.minFac ∣ q.natAbs := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
    have hr2 : g.minFac ^ 2 ∣ 200 * sqfDK0 := by
      rw [← hnat]
      exact (pow_dvd_pow_of_dvd hrq 2).trans (dvd_mul_left _ _)
    have hrcop : Nat.Coprime (g.minFac ^ 2) 200 :=
      (hcop200.coprime_dvd_left hro).pow_left 2
    have hdvd : g.minFac * g.minFac ∣ sqfDK0 := by
      rw [← pow_two]
      exact hrcop.dvd_of_dvd_mul_left hr2
    exact hrp.not_isUnit (squarefree_sqfDK0 g.minFac hdvd)
  have hdvd : sqfDK0 ∣ (NumberField.discr K).natAbs * q.natAbs ^ 2 := by
    rw [hnat]
    exact dvd_mul_left sqfDK0 200
  exact (hcopq.pow_right 2).dvd_of_dvd_mul_right hdvd

theorem sqfDK0_le_abs_discr : (sqfDK0 : ℤ) ≤ |NumberField.discr K| := by
  have hpos : 0 < (NumberField.discr K).natAbs := Int.natAbs_pos.mpr discr_pos.ne'
  have hle : sqfDK0 ≤ (NumberField.discr K).natAbs :=
    Nat.le_of_dvd hpos sqfDK0_dvd_discr_natAbs
  rw [← Int.natCast_natAbs]
  exact_mod_cast hle

private lemma exp_nat_lt_of_nat_lt {D p q n : ℕ} (hq : 0 < q) (hn : n ≠ 0)
    (ha : Real.exp 1 < (p : ℝ) / q) (h : p ^ n < D * q ^ n) : Real.exp (n : ℝ) < (D : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : Real.exp (n : ℝ) < ((p : ℝ) / q) ^ n := by
    rw [← Real.exp_one_pow]
    exact pow_lt_pow_left₀ ha (Real.exp_pos 1).le hn
  have h2 : ((p : ℝ) / q) ^ n < (D : ℝ) := by
    rw [div_pow, div_lt_iff₀ (pow_pos hq' n)]
    exact_mod_cast h
  exact h1.trans h2

private lemma sqfDK0_gt_pow :
    28 ^ 300 < 740755034687386677184444926099286779389468097055824981223038284335371540435417883291353411806283812513109946355564527645167203198648958510134395579 * 10 ^ 300 := by
  decide +kernel

theorem three_hundred_le_log_abs_discr :
    (300 : ℝ) ≤ Real.log |(NumberField.discr K : ℝ)| := by
  have hpos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast discr_pos.ne')
  rw [Real.le_log_iff_exp_le hpos]
  have hsqf : (sqfDK0 : ℝ) =
      ((740755034687386677184444926099286779389468097055824981223038284335371540435417883291353411806283812513109946355564527645167203198648958510134395579 : ℕ) : ℝ) := by
    unfold sqfDK0 rem31 p23 p27 p80
    norm_num
  have h1 : Real.exp 1 < ((28 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp ((300 : ℕ) : ℝ) < (sqfDK0 : ℝ) := by
    rw [hsqf]
    exact exp_nat_lt_of_nat_lt (n := 300) (by norm_num) (by norm_num) h1 sqfDK0_gt_pow
  have h3 : Real.exp (300 : ℝ) < (sqfDK0 : ℝ) := by
    simpa only [Nat.cast_ofNat] using h2
  have h4 : (sqfDK0 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    exact_mod_cast sqfDK0_le_abs_discr
  linarith

private lemma lt_exp_of_nat_lt {D p q s t n : ℕ} {x : ℝ} (hq : 0 < q) (ht : 0 < t)
    (ha : (p : ℝ) / q ≤ Real.exp 1) (hS : (s : ℝ) / t ≤ Real.exp x)
    (h : D * (q ^ n * t) < p ^ n * s) : (D : ℝ) < Real.exp (n + x) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h' : (D : ℝ) * ((q : ℝ) ^ n * t) < (p : ℝ) ^ n * s := by exact_mod_cast h
  have h3 : (D : ℝ) < ((p : ℝ) / q) ^ n * ((s : ℝ) / t) := by
    rw [div_pow, div_mul_div_comm, lt_div_iff₀ (by positivity)]
    exact h'
  have h1 : ((p : ℝ) / q) ^ n ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by positivity) ha n
  calc (D : ℝ) < ((p : ℝ) / q) ^ n * ((s : ℝ) / t) := h3
    _ ≤ Real.exp n * Real.exp x := mul_le_mul h1 hS (by positivity) (Real.exp_pos _).le
    _ = Real.exp (n + x) := (Real.exp_add _ _).symm

private lemma abs_dK0_key :
    148151006937477335436888985219857355877893619411164996244607656867074308087083576658270682361256762502621989271112905529033440639729791702026879115800
      * (10000000000 ^ 343 * 720000000000000000000000000)
    < 27182818283 ^ 343 * 1161596305184054466118435969 := by
  decide +kernel

theorem abs_dK0_lt_exp : |(dK0 : ℝ)| < Real.exp (3434783 / 10000) := by
  have hS : ∑ i ∈ Finset.range 7, (4783 / 10000 : ℝ) ^ i / (i.factorial : ℝ) =
      ((1161596305184054466118435969 : ℕ) : ℝ) / ((720000000000000000000000000 : ℕ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have h2 : ((1161596305184054466118435969 : ℕ) : ℝ) / ((720000000000000000000000000 : ℕ) : ℝ)
      ≤ Real.exp (4783 / 10000) := by
    rw [← hS]
    exact Real.sum_le_exp_of_nonneg (by norm_num) 7
  have ha : ((27182818283 : ℕ) : ℝ) / ((10000000000 : ℕ) : ℝ) ≤ Real.exp 1 :=
    le_of_lt (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9)
  have h4 := lt_exp_of_nat_lt (n := 343) (by norm_num) (by norm_num) ha h2 abs_dK0_key
  have he : ((343 : ℕ) : ℝ) + 4783 / 10000 = 3434783 / 10000 := by norm_num
  rw [he] at h4
  have hd : |(dK0 : ℝ)| =
      ((148151006937477335436888985219857355877893619411164996244607656867074308087083576658270682361256762502621989271112905529033440639729791702026879115800 : ℕ) : ℝ) := by
    unfold dK0
    norm_num
  rw [hd]
  exact h4

theorem bach_bound_dK0_lt : (51 : ℝ) / 10 * (Real.log |(dK0 : ℝ)|) ^ 2 < 601685 := by
  have hpos : (0 : ℝ) < |(dK0 : ℝ)| := abs_pos.mpr (by exact_mod_cast dK0_pos.ne')
  have hl : Real.log |(dK0 : ℝ)| < 3434783 / 10000 :=
    (Real.log_lt_iff_lt_exp hpos).mpr abs_dK0_lt_exp
  have h1 : (1 : ℝ) ≤ |(dK0 : ℝ)| := by
    unfold dK0
    norm_num
  have hl0 : 0 ≤ Real.log |(dK0 : ℝ)| := Real.log_nonneg h1
  have hsq : (Real.log |(dK0 : ℝ)|) ^ 2 < (3434783 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hl hl0 two_ne_zero
  have : (51 : ℝ) / 10 * (3434783 / 10000 : ℝ) ^ 2 < 601685 := by norm_num
  linarith

theorem bach_bound_discr_lt :
    (51 : ℝ) / 10 * (Real.log |(NumberField.discr K : ℝ)|) ^ 2 < 601685 := by
  have h1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    rw [abs_of_pos (by exact_mod_cast discr_pos)]
    have hpos : 1 ≤ NumberField.discr K := Int.add_one_le_of_lt discr_pos
    have hpos' : (1 : ℝ) ≤ (NumberField.discr K : ℝ) := by exact_mod_cast hpos
    linarith
  have h2 : |(NumberField.discr K : ℝ)| ≤ |(dK0 : ℝ)| := abs_discr_real_le_abs_dK0_real
  have hl0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg h1
  have hl : Real.log |(NumberField.discr K : ℝ)| ≤ Real.log |(dK0 : ℝ)| :=
    Real.log_le_log (by linarith) h2
  have hsq : (Real.log |(NumberField.discr K : ℝ)|) ^ 2 ≤ (Real.log |(dK0 : ℝ)|) ^ 2 :=
    pow_le_pow_left₀ hl0 hl 2
  have := bach_bound_dK0_lt
  linarith

end

end Conjectures.MathEncyclopedia.ExactRank31
