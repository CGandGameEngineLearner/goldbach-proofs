import Mathlib
import Conjectures.MathEncyclopedia.ExactRank30.Defs
import Conjectures.MathEncyclopedia.ExactRank30.TrivialECPP
import Conjectures.MathEncyclopedia.ExactRank28.Ideals
import Conjectures.MathEncyclopedia.ExactRank28.Upper

namespace Conjectures.MathEncyclopedia.ExactRank30

open Polynomial NumberField WeierstrassCurve WeierstrassCurve.Affine
open scoped Matrix

def q11 : ℕ := 25721454817

def q119 : ℕ :=
  97018222656318846556561979214040553412450110580812087282349817173780902099339117104673990259247421230916714670243202937

def rem30 : ℕ := q11 * q119

theorem prime_89310607 : Nat.Prime 89310607 :=
  prime_of_cert 89310607 5 [(2, 1), (3, 1), (7, 1), (11, 1), (79, 1), (2447, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 11),
        (by norm_num : Nat.Prime 79),
        (by norm_num : Nat.Prime 2447)])
    (by decide +kernel) (by decide +kernel)

theorem prime_q11 : Nat.Prime q11 :=
  prime_of_cert 25721454817 5 [(2, 5), (3, 2), (89310607, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        prime_89310607])
    (by decide +kernel) (by decide +kernel)

theorem prime_720791 : Nat.Prime 720791 :=
  prime_of_cert 720791 7 [(2, 1), (5, 1), (7, 2), (1471, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 1471)])
    (by decide +kernel) (by decide +kernel)

theorem prime_62858879 : Nat.Prime 62858879 :=
  prime_of_cert 62858879 13 [(2, 1), (19, 1), (79, 1), (20939, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 19),
        (by norm_num : Nat.Prime 79),
        (by norm_num : Nat.Prime 20939)])
    (by decide +kernel) (by decide +kernel)

theorem prime_e13 : Nat.Prime 1438895092455952063 :=
  prime_of_cert 1438895092455952063 3
    [(2, 1), (3, 1), (67, 1), (79, 1), (720791, 1), (62858879, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 67),
        (by norm_num : Nat.Prime 79),
        prime_720791,
        prime_62858879])
    (by decide +kernel) (by decide +kernel)

theorem prime_e12 : Nat.Prime 653115921362420012948677 :=
  prime_of_ecppCheck
    653115921362420012948677
    1438895092455952063
    0
    416663676263361467928597
    433222643917954082099230
    342978308670704654481643
    prime_e13 (by decide +kernel)

theorem prime_e11 : Nat.Prime 23588729458001467786121976028717 :=
  prime_of_ecppCheck
    23588729458001467786121976028717
    653115921362420012948677
    0
    16422455291695378439977004845903
    15037453598456117411805044902518
    18691560012857037893708050936914
    prime_e12 (by decide +kernel)

theorem prime_e10 : Nat.Prime 52414720479898063910019196919403001297282231 :=
  prime_of_ecppCheck
    52414720479898063910019196919403001297282231
    23588729458001467786121976028717
    0
    9037691255858596066635792023062199271228132
    44868545857445514393758584009251573387109460
    35612347064013155054957693286221757738268880
    prime_e11 (by decide +kernel)

theorem prime_e9 : Nat.Prime 297872856487260697200639983809797401876346984037 :=
  prime_of_ecppCheck
    297872856487260697200639983809797401876346984037
    52414720479898063910019196919403001297282231
    0
    275388848605009073435721762109279522053080154932
    259757364950967833867483999995153532324246754922
    198460186826653881116334312183059330115431400388
    prime_e10 (by decide +kernel)

theorem prime_e8 : Nat.Prime 20199821684118838074820513193717596370881119405613274109529059821 :=
  prime_of_ecppCheck
    20199821684118838074820513193717596370881119405613274109529059821
    297872856487260697200639983809797401876346984037
    10714678000836089305322637609153860051055149396134635383616231558
    0
    8701112003939014146242891875334660948293850759468487173329976499
    7413150833795534191296048158450235863049392933097346244632141558
    prime_e9 (by decide +kernel)

theorem prime_e7 : Nat.Prime 3196441922299530731206128011056332760673837699540233695739052164385468509 :=
  prime_of_ecppCheck
    3196441922299530731206128011056332760673837699540233695739052164385468509
    20199821684118838074820513193717596370881119405613274109529059821
    3196441922299530731206128011056332760673837699540233695739052164385468508
    0
    3034537527166973899879542165117813670466761123433558805149925340854756140
    2876456983938479983595990882726577108697335870562885947204717216708007958
    prime_e8 (by decide +kernel)

theorem prime_e6 : Nat.Prime 817889477778692834561915337439070802391107362494589203404516677370562300986961519 :=
  prime_of_ecppCheck
    817889477778692834561915337439070802391107362494589203404516677370562300986961519
    3196441922299530731206128011056332760673837699540233695739052164385468509
    0
    157223744900684165365159828557519654437995441448356150936902764379793143342378167
    809265770410798884166413589752563530125376804144801691488861834257991611299291739
    450895916966133288023292115882728898266724611887710352452424604978091826027176568
    prime_e7 (by decide +kernel)

theorem prime_e5 : Nat.Prime 10051861681900134936765939497126180161386709432367876933960365956491606081656602440186051 :=
  prime_of_ecppCheck
    10051861681900134936765939497126180161386709432367876933960365956491606081656602440186051
    817889477778692834561915337439070802391107362494589203404516677370562300986961519
    10051861681900134936765939497126180161386709432367876933960365956491606081656602388518176
    10051861681900134936765939497126180161386709432367876933960365956491606081656426666075301
    9869795725693942631737167261930600264114418171354266455908030097071053890079328620142629
    7300351197754961949627588772024198437527421521780548700942697555467669873500138622454983
    prime_e6 (by decide +kernel)

theorem prime_e4 : Nat.Prime 1246430848555616732158976497643646340011951968555720258266391128983547544336124246052200577 :=
  prime_of_ecppCheck
    1246430848555616732158976497643646340011951968555720258266391128983547544336124246052200577
    10051861681900134936765939497126180161386709432367876933960365956491606081656602440186051
    1190122344930716770889711200889984434955157542406739858579772487543266886720080909311314371
    920616405665857134586473912331915860604985934614798665650493046938501806173426034303894136
    649385581131693886922810943774746651362252953782779080726447159596498449212332620002320298
    1238690806653727305539245796920864790254655337812216302732822810374162490018996772203953327
    prime_e5 (by decide +kernel)

theorem prime_e3 : Nat.Prime 800740830745039190390694794451714787274858267303912960265896248289163889309496347147959351096787 :=
  prime_of_ecppCheck
    800740830745039190390694794451714787274858267303912960265896248289163889309496347147959351096787
    1246430848555616732158976497643646340011951968555720258266391128983547544336124246052200577
    0
    515122834248262406017537020580511885915330706548899998700924814556846327376147005833895339844105
    539541193023859011118516787461788926336927870684258411987367105712491942584112283630352491056646
    320506937032401831498438983565213824893315521164841914537723923393113881421315244356388192966931
    prime_e4 (by decide +kernel)

theorem prime_e2 : Nat.Prime 51603051155032230567640548975105227691339848652004798406747621788537029457527246010785748693892653920420893 :=
  prime_of_ecppCheck
    51603051155032230567640548975105227691339848652004798406747621788537029457527246010785748693892653920420893
    800740830745039190390694794451714787274858267303912960265896248289163889309496347147959351096787
    20729682804108087486794226274733593543041896841335982676400754352644705725092090411798463368842536595466550
    28236315992608931620186460675136491451243315289996850485014382620390612559487770804911622472141650202311920
    9366812953528676407911510176143547863192545215857933425111349490910877938236896276065216130872015551658086
    5509771731128640465333983378863151150325439125424983117627549462094271306816962198320387137133718228421338
    prime_e3 (by decide +kernel)

theorem prime_q119 : Nat.Prime q119 :=
  prime_of_ecppCheck
    q119
    51603051155032230567640548975105227691339848652004798406747621788537029457527246010785748693892653920420893
    1
    0
    94629784460510752566801500549494648635914639844842182054106896442871963867770779917599506152113229887110041057838707349
    71378554964054519227981168620232493696682946125146065707337607609693064886021882353982554402391403764064869423220892297
    prime_e2 (by decide +kernel)

theorem prime_4349 : Nat.Prime 4349 := by norm_num

theorem squarefree_rem30 : Squarefree rem30 := by
  unfold rem30
  have hc : Nat.Coprime q11 q119 := by unfold q11 q119; norm_num
  exact (Nat.squarefree_mul hc).mpr
    ⟨prime_q11.prime.irreducible.squarefree, prime_q119.prime.irreducible.squarefree⟩

theorem squarefree_rem30_int : Squarefree (rem30 : ℤ) :=
  Int.squarefree_natCast.mpr squarefree_rem30

theorem squarefree_cofactor30_nat : Squarefree (4349 * rem30 : ℕ) := by
  have hc : Nat.Coprime 4349 rem30 := by unfold rem30 q11 q119; norm_num
  exact (Nat.squarefree_mul hc).mpr ⟨prime_4349.prime.irreducible.squarefree, squarefree_rem30⟩

theorem squarefree_cofactor30_int : Squarefree (4349 * (q11 : ℤ) * (q119 : ℤ)) := by
  have h := Int.squarefree_natCast.mpr squarefree_cofactor30_nat
  convert h using 1
  unfold rem30
  push_cast
  ring

def oddDK0 : ℕ := 7 * 13 * 53 * 67 * 4349 * rem30

theorem squarefree_oddDK0 : Squarefree oddDK0 := by
  have h713 : Squarefree (7 * 13 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨(by norm_num : Nat.Prime 7).prime.irreducible.squarefree,
       (by norm_num : Nat.Prime 13).prime.irreducible.squarefree⟩
  have h53 : Squarefree (7 * 13 * 53 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨h713, (by norm_num : Nat.Prime 53).prime.irreducible.squarefree⟩
  have h67 : Squarefree (7 * 13 * 53 * 67 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨h53, (by norm_num : Nat.Prime 67).prime.irreducible.squarefree⟩
  have h4349 : Squarefree (7 * 13 * 53 * 67 * 4349 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr ⟨h67, prime_4349.prime.irreducible.squarefree⟩
  have hc : Nat.Coprime (7 * 13 * 53 * 67 * 4349) rem30 := by
    unfold rem30 q11 q119
    norm_num
  exact (Nat.squarefree_mul hc).mpr ⟨h4349, squarefree_rem30⟩

def I30 : ℤ := 29197887527720831512320000

def dK0 : ℤ :=
  -14027823945263959520298605955177986495932276382773034801045245849720671062132981674694698534428675621499353520782714293823458755062036574244

theorem discG_factorisation :
    discG = -(2 ^ 24 * 3 ^ 12 * 5 ^ 8 * 7 ^ 5 * 13 ^ 5 * 31 ^ 2 * 41 ^ 2 * 47 ^ 4 * 53 ^ 3 * 67 ^ 3 * 379 ^ 2) *
      (4349 * (q11 : ℤ) * (q119 : ℤ)) := by
  unfold discG q11 q119
  norm_num

theorem dK0_factorisation :
    dK0 = -(2 ^ 2 * 7 * 13 * 53 * 67 * 4349 * (q11 : ℤ) * (q119 : ℤ)) := by
  unfold dK0 q11 q119
  norm_num

theorem dK0_eq_neg_four_mul_oddDK0 : dK0 = -(4 * (oddDK0 : ℤ)) := by
  unfold dK0 oddDK0 rem30 q11 q119
  norm_num

theorem discG_eq_dK0_mul_sq : discG = dK0 * I30 ^ 2 := by
  unfold discG dK0 I30
  norm_num

theorem dK0_neg : dK0 < 0 := by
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
  (θ ^ 2 + 32338976661302882190178038648377 * θ
    - 2152203042777797856891678933981154457165739000317165781873043128) / 29197887527720831512320000

theorem isIntegral_ω₃ : IsIntegral ℤ ω₃ := by
  refine ⟨X ^ 3
    + 348556933083321022951505042181102040252230349882846540413668329361686973453 * X
    - 746632086357393908272168272137970847260295937786173388773526966582967111649873938541770187638737851876218094236,
    by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  unfold ω₃
  linear_combination ((1 / 24891684855816670162150918836776631487270350419257935567066759168000000000000 : K) * θ ^ 3
    + (9701692998390864657053411594513 / 2489168485581667016215091883677663148727035041925793556706675916800000000000 : K) * θ ^ 2
    - (10097369962868806455449139600079185033403807796277376752442583 / 2765742761757407795794546537419625720807816713250881729674084352000000000000 : K) * θ
    - (364335353676712096460806377057864685615685491911419286903375227457798563618526830790871453 / 62869220807360606378308477391790000927619037853493401747456000000000000 : K)) * θ_rel

def ωv : Fin 3 → K := ![1, θ, ω₃]

theorem isIntegral_ωv (i : Fin 3) : IsIntegral ℤ (ωv i) := by
  fin_cases i
  · exact isIntegral_one
  · exact isIntegral_θ
  · exact isIntegral_ω₃

private def Pω : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, -2152203042777797856891678933981154457165739000317165781873043128 / 29197887527720831512320000;
     0, 1, 32338976661302882190178038648377 / 29197887527720831512320000;
     0, 0, 1 / 29197887527720831512320000]

private lemma det_Pω : Pω.det = 1 / 29197887527720831512320000 := by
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

theorem discr_neg : NumberField.discr K < 0 := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have h := dK0_neg
  rw [← hq] at h
  by_contra hd
  exact absurd h (not_lt.mpr (mul_nonneg (not_lt.mp hd) (sq_nonneg q)))

theorem abs_discr_le_abs_dK0 : |NumberField.discr K| ≤ |dK0| := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h := dK0_neg
    rw [← hq] at h
    simp at h
  have h1 : 1 ≤ q ^ 2 := by
    have : 0 < q ^ 2 := by positivity
    linarith
  rw [abs_of_neg discr_neg, abs_of_neg dK0_neg, ← hq]
  nlinarith [discr_neg]

theorem abs_discr_real_le_abs_dK0_real : |(NumberField.discr K : ℝ)| ≤ |(dK0 : ℝ)| := by
  exact_mod_cast abs_discr_le_abs_dK0

theorem oddDK0_dvd_discr_natAbs : oddDK0 ∣ (NumberField.discr K).natAbs := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  rw [dK0_eq_neg_four_mul_oddDK0] at hq
  have hnat : (NumberField.discr K).natAbs * q.natAbs ^ 2 = 4 * oddDK0 := by
    have h := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg] using h
  have hcop4 : Nat.Coprime oddDK0 4 := by
    unfold oddDK0 rem30 q11 q119
    norm_num
  have hcopq : Nat.Coprime oddDK0 q.natAbs := by
    by_contra hnc
    set g := Nat.gcd oddDK0 q.natAbs
    have hg1 : g ≠ 1 := hnc
    have hrp : g.minFac.Prime := Nat.minFac_prime hg1
    have hro : g.minFac ∣ oddDK0 := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
    have hrq : g.minFac ∣ q.natAbs := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
    have hr2 : g.minFac ^ 2 ∣ 4 * oddDK0 := by
      rw [← hnat]
      exact (pow_dvd_pow_of_dvd hrq 2).trans (dvd_mul_left _ _)
    have hrcop : Nat.Coprime (g.minFac ^ 2) 4 :=
      (hcop4.coprime_dvd_left hro).pow_left 2
    have hdvd : g.minFac * g.minFac ∣ oddDK0 := by
      rw [← pow_two]
      exact hrcop.dvd_of_dvd_mul_left hr2
    exact hrp.not_isUnit (squarefree_oddDK0 g.minFac hdvd)
  have hdvd : oddDK0 ∣ (NumberField.discr K).natAbs * q.natAbs ^ 2 := by
    rw [hnat]
    exact dvd_mul_left oddDK0 4
  exact (hcopq.pow_right 2).dvd_of_dvd_mul_right hdvd

theorem oddDK0_le_abs_discr : (oddDK0 : ℤ) ≤ |NumberField.discr K| := by
  have hpos : 0 < (NumberField.discr K).natAbs := Int.natAbs_pos.mpr discr_neg.ne
  have hle : oddDK0 ≤ (NumberField.discr K).natAbs :=
    Nat.le_of_dvd hpos oddDK0_dvd_discr_natAbs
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

private lemma oddDK0_gt_pow :
    28 ^ 300 < 3506955986315989880074651488794496623983069095693258700261311462430167765533245418673674633607168905374838380195678573455864688765509143561 * 10 ^ 300 := by
  decide +kernel

theorem three_hundred_le_log_abs_discr :
    (300 : ℝ) ≤ Real.log |(NumberField.discr K : ℝ)| := by
  have hpos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast discr_neg.ne)
  rw [Real.le_log_iff_exp_le hpos]
  have hodd : (oddDK0 : ℝ) =
      ((3506955986315989880074651488794496623983069095693258700261311462430167765533245418673674633607168905374838380195678573455864688765509143561 : ℕ) : ℝ) := by
    unfold oddDK0 rem30 q11 q119
    norm_num
  have h1 : Real.exp 1 < ((28 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp ((300 : ℕ) : ℝ) < (oddDK0 : ℝ) := by
    rw [hodd]
    exact exp_nat_lt_of_nat_lt (n := 300) (by norm_num) (by norm_num) h1 oddDK0_gt_pow
  have h3 : Real.exp (300 : ℝ) < (oddDK0 : ℝ) := by
    simpa only [Nat.cast_ofNat] using h2
  have h4 : (oddDK0 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    exact_mod_cast oddDK0_le_abs_discr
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
    14027823945263959520298605955177986495932276382773034801045245849720671062132981674694698534428675621499353520782714293823458755062036574244
      * (10000000000 ^ 320 * 3750000000000000)
    < 27182818283 ^ 320 * 5583143172603499 := by
  decide +kernel

theorem abs_dK0_lt_exp : |(dK0 : ℝ)| < Real.exp (320398 / 1000) := by
  have hS : ∑ i ∈ Finset.range 6, (398 / 1000 : ℝ) ^ i / (i.factorial : ℝ) =
      ((5583143172603499 : ℕ) : ℝ) / ((3750000000000000 : ℕ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have h2 : ((5583143172603499 : ℕ) : ℝ) / ((3750000000000000 : ℕ) : ℝ)
      ≤ Real.exp (398 / 1000) := by
    rw [← hS]
    exact Real.sum_le_exp_of_nonneg (by norm_num) 6
  have ha : ((27182818283 : ℕ) : ℝ) / ((10000000000 : ℕ) : ℝ) ≤ Real.exp 1 :=
    le_of_lt (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9)
  have h4 := lt_exp_of_nat_lt (n := 320) (by norm_num) (by norm_num) ha h2 abs_dK0_key
  have he : ((320 : ℕ) : ℝ) + 398 / 1000 = 320398 / 1000 := by norm_num
  rw [he] at h4
  have hd : |(dK0 : ℝ)| =
      ((14027823945263959520298605955177986495932276382773034801045245849720671062132981674694698534428675621499353520782714293823458755062036574244 : ℕ) : ℝ) := by
    unfold dK0
    norm_num
  rw [hd]
  exact h4

theorem bach_bound_dK0_lt : (51 : ℝ) / 10 * (Real.log |(dK0 : ℝ)|) ^ 2 < 523540 := by
  have hpos : (0 : ℝ) < |(dK0 : ℝ)| := abs_pos.mpr (by exact_mod_cast dK0_neg.ne)
  have hl : Real.log |(dK0 : ℝ)| < 320398 / 1000 :=
    (Real.log_lt_iff_lt_exp hpos).mpr abs_dK0_lt_exp
  have h1 : (1 : ℝ) ≤ |(dK0 : ℝ)| := by
    unfold dK0
    norm_num
  have hl0 : 0 ≤ Real.log |(dK0 : ℝ)| := Real.log_nonneg h1
  have hsq : (Real.log |(dK0 : ℝ)|) ^ 2 < (320398 / 1000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hl hl0 two_ne_zero
  have : (51 : ℝ) / 10 * (320398 / 1000 : ℝ) ^ 2 < 523540 := by norm_num
  linarith

theorem bach_bound_discr_lt :
    (51 : ℝ) / 10 * (Real.log |(NumberField.discr K : ℝ)|) ^ 2 < 523540 := by
  have h1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    rw [abs_of_neg (by exact_mod_cast discr_neg)]
    have hneg : NumberField.discr K ≤ -1 := Int.le_sub_one_of_lt discr_neg
    have hneg' : (NumberField.discr K : ℝ) ≤ -1 := by exact_mod_cast hneg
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

end Conjectures.MathEncyclopedia.ExactRank30
