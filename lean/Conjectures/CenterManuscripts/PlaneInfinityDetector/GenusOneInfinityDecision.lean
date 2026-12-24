import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_AddLaw
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_Branches12
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_Branch3Base
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_Branch3Sound
import Conjectures.CenterManuscripts.PlaneInfiniteByGenus
import Conjectures.CenterManuscripts.PlaneGenusOneTest
import Conjectures.CenterManuscripts.PlaneRationalityDecision
import Conjectures.CenterManuscripts.SystemAlgebraicDecision
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.MordellWeilIndex

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

open Polynomial MvPolynomial WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
open HilbertExactEvaluation HilbertRationalCodec

lemma checkNoB_complete {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} {fSys : List Poly → Bool}
    (hr : ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point)
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {l : T} (hw : NoBSpec l) :
    ∃ c : NoBCert, checkNoB r fSys l c = true := by
  classical
  obtain ⟨w⟩ := hw
  have hEllQ : (shortE w.A w.B).IsElliptic := w.isElliptic
  have hdisc : 4 * w.A ^ 3 + 27 * w.B ^ 2 ≠ 0 := (isElliptic_shortE_iff w.A w.B).mp hEllQ
  have hEllK : (shortEF K w.A w.B).IsElliptic := isElliptic_shortEF w.A w.B hdisc
  have hA : (fromRatF w.A).2 ≠ 0 := fromRatF_den_ne_zero w.A
  have hB : (fromRatF w.B).2 ≠ 0 := fromRatF_den_ne_zero w.B
  choose liftEq hliftEq using fun g : MvPolynomial (Fin w.N) ℚ => exists_poly_of_mv w.N g
  choose liftMap hliftMap using fun i : Fin w.N => exists_poly_of_mv 2 (w.mapToC i)
  choose liftPhi hliftPhi using fun (p : Fin 3 → MvPolynomial (Fin w.N) ℚ) (j : Fin 3) =>
    exists_poly_of_mv w.N (p j)
  choose liftAct hliftAct using fun (h : Fin w.N → MvPolynomial (Fin (3 + w.N)) ℚ) (i : Fin w.N) =>
    exists_poly_of_mv (3 + w.N) (h i)
  let eqsRaw : List Poly := w.eqs.map liftEq
  let mapRaw : List Poly := List.ofFn liftMap
  let phiRaw : List TriplePoly := w.phiPatches.map (fun p => (liftPhi p 0, liftPhi p 1, liftPhi p 2))
  let actRaw : List (List Poly) := w.actPatches.map (fun h => List.ofFn (liftAct h))
  let eqs : List Poly := eqsRaw.map (restrictN w.N)
  let mapToC : List Poly := mapRaw.map (restrictN 2)
  let phiPatches : List TriplePoly :=
    phiRaw.map (fun p => (restrictN w.N p.1, restrictN w.N p.2.1, restrictN w.N p.2.2))
  let actPatches : List (List Poly) := actRaw.map (fun h => h.map (restrictN (3 + w.N)))
  have heqs_mem : ∀ g ∈ eqs, ∃ g0 ∈ w.eqs, ∀ (x : ℕ → K),
      MvPolynomial.aeval x (SystemOps.P g) = MvPolynomial.aeval (fun i : Fin w.N => x i.1) g0 := by
    intro g hg
    obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg1
    exact ⟨g0, hg0, fun x => by rw [aeval_restrictN_fin, hliftEq]⟩
  have heqs_all_iff : ∀ x : ℕ → K,
      (∀ g ∈ eqs, MvPolynomial.aeval x (SystemOps.P g) = 0) ↔
        ∀ g0 ∈ w.eqs, MvPolynomial.aeval (fun i : Fin w.N => x i.1) g0 = 0 := by
    intro x
    constructor
    · intro h g0 hg0
      have hmem : restrictN w.N (liftEq g0) ∈ eqs :=
        List.mem_map.mpr ⟨liftEq g0, List.mem_map.mpr ⟨g0, hg0, rfl⟩, rfl⟩
      have h0 := h _ hmem
      rwa [aeval_restrictN_fin, hliftEq] at h0
    · intro h g hg
      obtain ⟨g0, hg0, hgx⟩ := heqs_mem g hg
      rw [hgx]
      exact h g0 hg0
  have hmap_len : mapToC.length = w.N := by simp [mapToC, mapRaw]
  have hmap_getD : ∀ (i : Fin w.N) (x : ℕ → K),
      MvPolynomial.aeval x (SystemOps.P (mapToC.getD i.1 [])) =
        MvPolynomial.aeval ![x 0, x 1] (w.mapToC i) := by
    intro i x
    rw [List.getD_eq_getElem _ _ (by rw [hmap_len]; exact i.2)]
    simp only [mapToC, mapRaw, List.getElem_map, List.getElem_ofFn, aeval_restrictN_fin, hliftMap]
    exact congrArg (fun v => MvPolynomial.aeval v (w.mapToC i))
      (funext fun j => by fin_cases j <;> rfl)
  have hphi_mem : ∀ p ∈ phiPatches, ∃ p0 ∈ w.phiPatches, ∀ x : ℕ → K,
      evalTriple x p = fun j : Fin 3 => MvPolynomial.aeval (fun i : Fin w.N => x i.1) (p0 j) := by
    intro p hp
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp1
    refine ⟨p0, hp0, fun x => ?_⟩
    ext j
    fin_cases j <;> simp only [evalTriple, aeval_restrictN_fin, hliftPhi, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hphi_of_w : ∀ p0 ∈ w.phiPatches, ∃ p ∈ phiPatches, ∀ x : ℕ → K,
      evalTriple x p = fun j : Fin 3 => MvPolynomial.aeval (fun i : Fin w.N => x i.1) (p0 j) := by
    intro p0 hp0
    refine ⟨(restrictN w.N (liftPhi p0 0), restrictN w.N (liftPhi p0 1), restrictN w.N (liftPhi p0 2)),
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p0, hp0, rfl⟩, rfl⟩, fun x => ?_⟩
    ext j
    fin_cases j <;> simp only [evalTriple, aeval_restrictN_fin, hliftPhi, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hact_mem : ∀ h ∈ actPatches, ∃ h0 ∈ w.actPatches, h.length = w.N ∧
      ∀ (i : Fin w.N) (x : ℕ → K),
        MvPolynomial.aeval x (SystemOps.P (h.getD i.1 [])) =
          MvPolynomial.aeval (Fin.append (fun j : Fin 3 => x j.1) (fun j : Fin w.N => x (3 + j.1)))
            (h0 i) := by
    intro h hh
    obtain ⟨h1, hh1, rfl⟩ := List.mem_map.mp hh
    obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh1
    refine ⟨h0, hh0, by simp, fun i x => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [i.2])]
    simp only [List.getElem_map, List.getElem_ofFn, aeval_restrictN_fin, hliftAct, fin_append_eq_of_nat]
  have hact_of_w : ∀ h0 ∈ w.actPatches, ∃ h ∈ actPatches, h.length = w.N ∧
      ∀ (i : Fin w.N) (x : ℕ → K),
        MvPolynomial.aeval x (SystemOps.P (h.getD i.1 [])) =
          MvPolynomial.aeval (Fin.append (fun j : Fin 3 => x j.1) (fun j : Fin w.N => x (3 + j.1)))
            (h0 i) := by
    intro h0 hh0
    refine ⟨(List.ofFn (liftAct h0)).map (restrictN (3 + w.N)),
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨h0, hh0, rfl⟩, rfl⟩, by simp, fun i x => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [i.2])]
    simp only [List.getElem_map, List.getElem_ofFn, aeval_restrictN_fin, hliftAct, fin_append_eq_of_nat]
  have hr_eq : r (0, 0, 0, w.A, w.B) = Module.finrank ℤ (shortE w.A w.B).toAffine.Point :=
    @hr (0, 0, 0, w.A, w.B) hEllQ
  obtain ⟨R, _, hR_nd, hR_on, hR_len, S, hS_iff, hS_cov⟩ :=
    findCosetReps_spec w.A w.B w.hm hr_eq
  let G := (shortE w.A w.B).toAffine.Point
  have hm_fin : Module.Finite ℤ G := fieldMordellWeil_rat (shortE w.A w.B)
  let mh := nsmulAddMonoidHom (α := G) w.m
  obtain ⟨hfinQ, hcardQ⟩ :=
    Conjectures.CenterManuscripts.MordellWeilIndex G w.m (Nat.lt_of_lt_of_le Nat.zero_lt_one w.hm)
  let _ : Fintype (G ⧸ mh.range) := Fintype.ofFinite (G ⧸ mh.range)
  have hS_card : S.card = R.length := by
    have himg : S.image (toOpt (A := w.A) (B := w.B)) = R.toFinset := by
      ext p
      simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨P, hP, rfl⟩
        exact (hS_iff P).mp hP
      · intro hp
        obtain ⟨P, hP⟩ := (onCurve_iff p).mp (hR_on p hp)
        exact ⟨P, (hS_iff P).mpr (hP.symm ▸ hp), hP⟩
    rw [← List.toFinset_card_of_nodup hR_nd, ← himg, Finset.card_image_of_injective _ toOpt_injective]
  have hS_injQ : Set.InjOn (QuotientAddGroup.mk : G → G ⧸ mh.range) (S : Set G) := by
    apply Finset.card_image_iff.mp
    have huniv : S.image (QuotientAddGroup.mk : G → G ⧸ mh.range) = Finset.univ := by
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨t, ht, z, hz⟩ := hS_cov (Quotient.out q)
      refine ⟨t, ht, ?_⟩
      have hqt : (QuotientAddGroup.mk t : G ⧸ mh.range) = QuotientAddGroup.mk (Quotient.out q) := by
        apply QuotientAddGroup.eq.mpr
        refine AddMonoidHom.mem_range.mpr ⟨z, ?_⟩
        simp only [mh, nsmulAddMonoidHom_apply]
        rw [← hz]; abel
      exact hqt.trans (Quotient.out_eq q)
    rw [huniv, Finset.card_univ, hS_card, hR_len, hr_eq, ← card_mTorsion_eq_length w.A w.B w.hm,
      ← hcardQ, Nat.card_eq_fintype_card]
  have hR_pair : R.Pairwise (fun p q => sameCosetBool w.A w.B w.m p q = false) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    obtain ⟨P, hP⟩ := (onCurve_iff R[i]).mp (hR_on R[i] (List.getElem_mem hi))
    obtain ⟨Q, hQ⟩ := (onCurve_iff R[j]).mp (hR_on R[j] (List.getElem_mem hj))
    have hPS : P ∈ S := (hS_iff P).mpr (hP.symm ▸ List.getElem_mem hi)
    have hQS : Q ∈ S := (hS_iff Q).mpr (hQ.symm ▸ List.getElem_mem hj)
    have hnePQ : P ≠ Q := by
      intro heq
      have hrij : R[i] = R[j] := by rw [← hP, heq, hQ]
      have hneij := (List.nodup_iff_injective_getElem.mp hR_nd).ne
        (Fin.ne_of_lt (show (⟨i, hi⟩ : Fin R.length) < ⟨j, hj⟩ from hij))
      exact hneij hrij
    cases hsc : sameCosetBool w.A w.B w.m R[i] R[j]
    · rfl
    · exfalso
      rw [← hP, ← hQ, sameCosetBool_iff w.A w.B w.hm] at hsc
      obtain ⟨z, hz⟩ := hsc
      have hqeq : (QuotientAddGroup.mk P : G ⧸ mh.range) = QuotientAddGroup.mk Q := by
        apply QuotientAddGroup.eq.mpr
        refine AddMonoidHom.mem_range.mpr ⟨-z, ?_⟩
        have hneg : w.m • (-z) = -(w.m • z) := map_neg (nsmulAddMonoidHom (α := G) w.m) z
        simp only [mh, nsmulAddMonoidHom_apply]
        rw [hneg, hz]; abel
      exact hnePQ (hS_injQ hPS hQS hqeq)
  have hex_chart : ∀ (p : Option (ℚ × ℚ)) (_ : p ∈ R) (k : Fin w.N),
      ∃ hs : List DenseIntPoly,
        checkFiberEmpty fSys w.N (sysFiber eqs phiPatches p k.1) hs = true := by
    intro p hp k
    obtain ⟨P, hP⟩ := (onCurve_iff p).mp (hR_on p hp)
    let Fib : Set (Fin w.N → K) :=
      {z : Fin w.N → K | z k = 1 ∧ (∀ g ∈ w.eqs, MvPolynomial.aeval z g = 0) ∧
        ∀ α ∈ w.phiPatches, SameProj3 (fun j => MvPolynomial.aeval z (α j)) (optToProjK (toOpt P))}
    have hFib_fin : Fib.Finite := w.fibers_finite P k
    have hex_j : ∀ j : Fin w.N, ∃ h : DenseIntPoly, denseNonZero h = true ∧
        ∀ z ∈ Fib, Polynomial.aeval (z j) (toPolyF (denseToFracList h)) = 0 := fun j => by
      obtain ⟨h, hnz, hh⟩ := exists_denseIntPoly_of_finite ((fun z : Fin w.N → K => z j) '' Fib)
        (hFib_fin.image _)
      exact ⟨h, hnz, fun z hz => hh _ ⟨z, hz, rfl⟩⟩
    choose hJ hJ_nz hJ_zero using hex_j
    let hs : List DenseIntPoly := List.ofFn hJ
    refine ⟨hs, ?_⟩
    unfold checkFiberEmpty
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨by simp [hs], fun h hh => ?_⟩, fun j hj => ?_⟩, fun v hv => ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hh
      exact hJ_nz j
    · cases hf : fSys (sysFiber eqs phiPatches p k.1 ++
        [subP (mulP (varP w.N) (denseToSys j (hs.getD j []))) SystemOps.one])
      · rfl
      · exfalso
        obtain ⟨x, hx⟩ := (hfSys _).mp hf
        let z : Fin w.N → K := fun i => x i.1
        have hzFib : z ∈ Fib := by
          refine ⟨?_, ?_, ?_⟩
          · have h1 := hx _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ List.mem_cons_self)))
            simpa [P_subP, P_varP, SystemOps.oneP, sub_eq_zero, z] using h1
          · exact (heqs_all_iff x).mp fun g hg =>
              hx g (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg)))
          · intro α0 hα0
            obtain ⟨α, hα, hαx⟩ := hphi_of_w α0 hα0
            have hsp := (all_sameProj3Polys_iff x α (optToTripleF p)).mp fun e he =>
              hx e (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨α, hα, he⟩)))
            rw [hαx x, evalTriple_optToTripleF, ← hP] at hsp
            exact hsp
        have hrab := hx _ (List.mem_append_right _ List.mem_cons_self)
        simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, aeval_denseToSys, sub_eq_zero] at hrab
        have hget : hs.getD j [] = hJ ⟨j, hj⟩ := by
          rw [List.getD_eq_getElem _ _ (by simp [hs, hj])]
          simp [hs]
        rw [hget, hJ_zero ⟨j, hj⟩ z hzFib, mul_zero] at hrab
        exact zero_ne_one hrab
    · obtain ⟨hv_len, hv_mem⟩ := (mem_listProd_iff _ v).mp hv
      have hv_lenN : v.length = w.N := by simpa [hs] using hv_len
      have hv_valid : ∀ j : Fin w.N, valid (v[j.1]'(hv_lenN.symm ▸ j.2)) := fun j => by
        have hm := hv_mem j.1 (by simp [hs, j.2])
        simp only [List.getElem_map, hs, List.getElem_ofFn] at hm
        exact ((mem_xRootCodesF_iff (allDenNZ_denseToFracList _)
          ((denseNonZero_iff _).mp (hJ_nz j)) _).mp hm).1
      have hvf_den : AllDenNZ (v.map fromCode) := by
        intro f hf
        obtain ⟨code, hcode, rfl⟩ := List.mem_map.mp hf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcode
        exact fromCode_den_ne_zero (hv_valid ⟨i, hv_lenN ▸ hi⟩)
      rw [List.any_eq_true]
      by_contra hall
      push Not at hall
      let zQ : Fin w.N → ℚ := fun j => outcomeQ (v[j.1]'(hv_lenN.symm ▸ j.2))
      have hval_i : ∀ i : Fin w.N, value ((v.map fromCode).getD i.1 zero) = zQ i := fun i => by
        rw [List.getD_eq_getElem _ _ (by simp [hv_lenN, i.2]), List.getElem_map]
        exact value_fromCode_eq_outcomeQ (hv_valid i)
      have he_zero : ∀ e ∈ sysFiber eqs phiPatches p k.1,
          MvPolynomial.aeval (fun i => value ((v.map fromCode).getD i zero)) (SystemOps.P e) = 0 := by
        intro e he
        obtain ⟨hd, hval⟩ := evalSysF_spec hvf_den e
        have hfz : fracZero (evalSysF (v.map fromCode) e) := by
          have h := hall e he
          simpa using h
        rw [← hval]
        exact (fracZero_iff _ hd).mp hfz
      have hzk : zQ k = 1 := by
        have h1 := he_zero _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
        simp only [P_subP, P_varP, SystemOps.oneP, map_sub, map_one, MvPolynomial.aeval_X,
          hval_i k, sub_eq_zero] at h1
        exact h1
      have hzeqs : ∀ g0 ∈ w.eqs, MvPolynomial.aeval zQ g0 = 0 := by
        intro g0 hg0
        have hmem : restrictN w.N (liftEq g0) ∈ eqs :=
          List.mem_map.mpr ⟨liftEq g0, List.mem_map.mpr ⟨g0, hg0, rfl⟩, rfl⟩
        have h1 := he_zero _ (List.mem_append_left _ (List.mem_append_left _ hmem))
        rw [aeval_restrictN_fin, hliftEq] at h1
        simpa only [hval_i] using h1
      exact w.no_rat_points zQ ⟨k, by rw [hzk]; exact one_ne_zero⟩ hzeqs
  choose chartHs hchartHs using fun (p : Option (ℚ × ℚ)) (hp : p ∈ R) (k : Fin w.N) =>
    hex_chart p hp k
  let cosetReps : List (Option (ℚ × ℚ) × List (List DenseIntPoly)) :=
    R.attach.map fun ⟨p, hp⟩ => (p, List.ofFn (fun k : Fin w.N => chartHs p hp k))
  have hcos_fst : cosetReps.map Prod.fst = R := by
    simp [cosetReps, List.map_map]
  refine ⟨(((w.A, w.B), (w.m, w.N)), ((eqsRaw, mapRaw), (phiRaw, actRaw)), cosetReps), ?_⟩
  unfold checkNoB checkPhiCompatAll checkActTargetAll checkActEquivAll checkCosetFibersAll
  dsimp only
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [discNZBool_iff hA hB, value_fromRatF, value_fromRatF]
    exact hdisc
  · exact decide_eq_true w.hm
  · exact decide_eq_true w.hN
  · exact decide_eq_true hmap_len
  · rw [List.all_eq_true]
    intro h hh
    obtain ⟨_, _, hlen, _⟩ := hact_mem h hh
    exact decide_eq_true hlen
  · rw [List.all_eq_true]
    intro g hg
    obtain ⟨g0, hg0, hgx⟩ := heqs_mem g hg
    cases hf : fSys (sysScaleEq w.N eqs g)
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := (hfSys _).mp hf
      let z : Fin w.N → K := fun i => x i.1
      have hze : ∀ f0 ∈ w.eqs, MvPolynomial.aeval z f0 = 0 :=
        (heqs_all_iff x).mp fun f hf' => hx f (List.mem_append_left _ hf')
      have ht : x w.N ≠ 0 := by
        have h1 := hx _ (List.mem_append_right _ List.mem_cons_self)
        simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, sub_eq_zero] at h1
        exact left_ne_zero_of_mul_eq_one h1
      have hnz : ∃ i : Fin w.N, z i ≠ 0 := by
        obtain ⟨i, hi⟩ := aeval_varList_nonzero
          (hx _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact ⟨i, by simpa [z] using hi⟩
      have hrab := hx _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, aeval_scaleVars, sub_eq_zero] at hrab
      have hsc := hgx (fun i => if i < w.N then x w.N * x i else 0)
      have hfn : (fun i : Fin w.N => if i.1 < w.N then x w.N * x i.1 else 0) = x w.N • z := by
        funext i; simp [z, i.2]
      rw [hsc, hfn, w.scale_eqs (x w.N) z ht hnz hze g0 hg0, mul_zero] at hrab
      exact zero_ne_one hrab
  · rw [List.all_eq_true]
    intro g hg
    obtain ⟨g0, hg0, hgx⟩ := heqs_mem g hg
    cases hf : fSys (sysMapLands (tToSys l) mapToC g)
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := (hfSys _).mp hf
      have hql : MvPolynomial.aeval ![x 0, x 1] (q l) = 0 := by
        have h1 := hx _ List.mem_cons_self
        rwa [aeval_tToSys_q] at h1
      have hrab := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, SystemOps.substEq, MvPolynomial.comp_aeval_apply, sub_eq_zero] at hrab
      rw [hgx] at hrab
      have hfn : (fun i : Fin w.N => MvPolynomial.aeval x (SystemOps.P (mapToC.getD i.1 []))) =
          fun i : Fin w.N => MvPolynomial.aeval ![x 0, x 1] (w.mapToC i) :=
        funext fun i => hmap_getD i x
      rw [hfn, w.map_lands ![x 0, x 1] hql g0 hg0, mul_zero] at hrab
      exact zero_ne_one hrab
  · refine (hfSys _).mpr ?_
    obtain ⟨u, huq, i₀, hi₀⟩ := w.map_nonempty
    let x0 : ℕ → K := fun k => if k = 0 then u 0 else if k = 1 then u 1 else 0
    have hdep : ∀ p ∈ mapToC, ∀ y : ℕ → K, (∀ k < 2, y k = x0 k) →
        MvPolynomial.aeval y (SystemOps.P p) = MvPolynomial.aeval x0 (SystemOps.P p) := by
      intro p hp y hy
      obtain ⟨p0, _, rfl⟩ := List.mem_map.mp hp
      rw [aeval_restrictN_two, aeval_restrictN_two]
      rw [hy 0 (by omega), hy 1 (by omega)]
    have hex : ∃ i : Fin mapToC.length, MvPolynomial.aeval x0 (SystemOps.P mapToC[i.1]) ≠ 0 := by
      have hiL : i₀.1 < mapToC.length := by rw [hmap_len]; exact i₀.2
      refine ⟨⟨i₀.1, hiL⟩, ?_⟩
      rw [← List.getD_eq_getElem _ [] hiL, hmap_getD i₀ x0]
      have h1 : ![x0 0, x0 1] = u := by funext j; fin_cases j <;> simp [x0]
      rwa [h1]
    obtain ⟨y, hy_lt, _, hy_nz⟩ := nonzeroEq_exists_ext 2 mapToC x0 hdep hex
    refine ⟨y, fun e he => ?_⟩
    simp only [sysMapNonempty, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [aeval_tToSys_q, hy_lt 0 (by omega), hy_lt 1 (by omega)]
      have h1 : ![x0 0, x0 1] = u := by funext j; fin_cases j <;> simp [x0]
      rwa [h1]
    · exact hy_nz
  · cases hf : fSys (sysPhiCover w.N eqs phiPatches)
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := (hfSys _).mp hf
      let z : Fin w.N → K := fun i => x i.1
      have hze : ∀ g0 ∈ w.eqs, MvPolynomial.aeval z g0 = 0 :=
        (heqs_all_iff x).mp fun g hg => hx g (List.mem_append_left _ (List.mem_append_left _ hg))
      have hnz : ∃ i : Fin w.N, z i ≠ 0 := by
        obtain ⟨i, hi⟩ := aeval_varList_nonzero
          (hx _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
        exact ⟨i, by simpa [z] using hi⟩
      obtain ⟨p0, hp0, j, hj⟩ := w.phi_cover z hnz hze
      obtain ⟨p, hp, hpx⟩ := hphi_of_w p0 hp0
      have hmem : ∀ q ∈ ([p.1, p.2.1, p.2.2] : List Poly), MvPolynomial.aeval x (SystemOps.P q) = 0 :=
        fun q hq => hx q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hq⟩))
      have htr0 : evalTriple x p j = 0 := by
        fin_cases j
        · exact hmem p.1 List.mem_cons_self
        · exact hmem p.2.1 (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hmem p.2.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hpx x] at htr0
      exact hj htr0
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨p0, hp0, hpx⟩ := hphi_mem p hp
    cases hf : fSys (sysPhiTarget (fromRatF w.A) (fromRatF w.B) w.N eqs p)
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := (hfSys _).mp hf
      let z : Fin w.N → K := fun i => x i.1
      have hze : ∀ g0 ∈ w.eqs, MvPolynomial.aeval z g0 = 0 :=
        (heqs_all_iff x).mp fun g hg => hx g (List.mem_append_left _ hg)
      have hnz : ∃ i : Fin w.N, z i ≠ 0 := by
        obtain ⟨i, hi⟩ := aeval_varList_nonzero
          (hx _ (List.mem_append_right _ List.mem_cons_self))
        exact ⟨i, by simpa [z] using hi⟩
      have hrab := hx _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, aeval_weierProjEq hA hB, value_fromRatF, hpx x, sub_eq_zero] at hrab
      rw [w.phi_target z hnz hze p0 hp0, sub_self, mul_zero] at hrab
      exact zero_ne_one hrab
  · rw [List.all_eq_true]
    intro p₁ hp₁
    obtain ⟨p₁0, hp₁0, hp₁x⟩ := hphi_mem p₁ hp₁
    rw [List.all_eq_true]
    intro p₂ hp₂
    obtain ⟨p₂0, hp₂0, hp₂x⟩ := hphi_mem p₂ hp₂
    rw [List.all_eq_true]
    intro mPoly hmP
    cases hf : fSys (sysPhiCompat w.N eqs mPoly)
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := (hfSys _).mp hf
      let z : Fin w.N → K := fun i => x i.1
      have hze : ∀ g0 ∈ w.eqs, MvPolynomial.aeval z g0 = 0 :=
        (heqs_all_iff x).mp fun g hg => hx g (List.mem_append_left _ hg)
      have ht : x w.N ≠ 0 := by
        have h1 := hx _ (List.mem_append_right _ List.mem_cons_self)
        simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, sub_eq_zero] at h1
        exact left_ne_zero_of_mul_eq_one h1
      have hnz : ∃ i : Fin w.N, z i ≠ 0 := by
        obtain ⟨i, hi⟩ := aeval_varList_nonzero
          (hx _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact ⟨i, by simpa [z] using hi⟩
      have hsp := w.phi_compat (x w.N) z ht hnz hze p₁0 hp₁0 p₂0 hp₂0
      have htr2 : evalTriple x (scaleVars w.N w.N p₂.1, scaleVars w.N w.N p₂.2.1, scaleVars w.N w.N p₂.2.2) =
          fun j : Fin 3 => MvPolynomial.aeval (x w.N • z) (p₂0 j) := by
        have h2 := hp₂x (fun i => if i < w.N then x w.N * x i else 0)
        have hfn : (fun i : Fin w.N => if i.1 < w.N then x w.N * x i.1 else 0) = x w.N • z := by
          funext i; simp [z, i.2]
        rw [hfn] at h2
        rw [← h2]
        ext j; fin_cases j <;> simp only [evalTriple, aeval_scaleVars, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
      have hm0 : MvPolynomial.aeval x (SystemOps.P mPoly) = 0 := by
        refine (all_sameProj3Polys_iff x p₁ _).mpr ?_ mPoly hmP
        rw [hp₁x x, htr2]
        exact hsp
      have hrab := hx _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, hm0, mul_zero, zero_sub] at hrab
      exact neg_ne_zero.mpr one_ne_zero hrab
  · cases hf : fSys (sysActCover (fromRatF w.A) (fromRatF w.B) w.N eqs actPatches)
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := (hfSys _).mp hf
      let e : Fin 3 → K := fun j => x j.1
      let z : Fin w.N → K := fun i => x (3 + i.1)
      have he : OnE w.A w.B e := by
        refine ⟨?_, ?_⟩
        · obtain ⟨j, hj⟩ := nonzeroEq_imp_exists_ne_zero
            (hx _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          fin_cases j
          · exact Or.inl (by simpa [e, P_varP] using hj)
          · exact Or.inr (Or.inl (by simpa [e, P_varP] using hj))
          · exact Or.inr (Or.inr (by simpa [e, P_varP] using hj))
        · have hw1 := hx _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
          rw [aeval_weierProjEq hA hB, value_fromRatF, value_fromRatF, sub_eq_zero] at hw1
          simpa [e, evalTriple, P_varP] using hw1
      have hnz : ∃ i : Fin w.N, z i ≠ 0 :=
        aeval_varList_nonzero (hx _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      have hze : ∀ g0 ∈ w.eqs, MvPolynomial.aeval z g0 = 0 := by
        intro g0 hg0
        have hg_mem : restrictN w.N (liftEq g0) ∈ eqs :=
          List.mem_map.mpr ⟨liftEq g0, List.mem_map.mpr ⟨g0, hg0, rfl⟩, rfl⟩
        have h1 := hx _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, hg_mem, rfl⟩)))
        rw [aeval_shiftN, aeval_restrictN_fin, hliftEq] at h1
        simpa [z] using h1
      obtain ⟨h0, hh0, i₀, hi₀⟩ := w.act_cover e z he hnz hze
      obtain ⟨h, hh, hlen, hget⟩ := hact_of_w h0 hh0
      have hiL : i₀.1 < h.length := hlen.symm ▸ i₀.2
      have hzero := hx h[i₀.1] (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨h, hh, List.getElem_mem hiL⟩))
      rw [← List.getD_eq_getElem _ [] hiL, hget i₀ x] at hzero
      exact hi₀ hzero
  · rw [List.all_eq_true]
    intro h hh
    obtain ⟨h0, hh0, _, hget⟩ := hact_mem h hh
    rw [List.all_eq_true]
    intro g hg
    obtain ⟨g0, hg0, hgx⟩ := heqs_mem g hg
    cases hf : fSys (sysActTarget (fromRatF w.A) (fromRatF w.B) w.N eqs h g)
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := (hfSys _).mp hf
      let e : Fin 3 → K := fun j => x j.1
      let z : Fin w.N → K := fun i => x (3 + i.1)
      have he : OnE w.A w.B e := by
        refine ⟨?_, ?_⟩
        · obtain ⟨j, hj⟩ := nonzeroEq_imp_exists_ne_zero
            (hx _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          fin_cases j
          · exact Or.inl (by simpa [e, P_varP] using hj)
          · exact Or.inr (Or.inl (by simpa [e, P_varP] using hj))
          · exact Or.inr (Or.inr (by simpa [e, P_varP] using hj))
        · have hw1 := hx _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
          rw [aeval_weierProjEq hA hB, value_fromRatF, value_fromRatF, sub_eq_zero] at hw1
          simpa [e, evalTriple, P_varP] using hw1
      have hnz : ∃ i : Fin w.N, z i ≠ 0 :=
        aeval_varList_nonzero (hx _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      have hze : ∀ f0 ∈ w.eqs, MvPolynomial.aeval z f0 = 0 := by
        intro f0 hf0
        have hf_mem : restrictN w.N (liftEq f0) ∈ eqs :=
          List.mem_map.mpr ⟨liftEq f0, List.mem_map.mpr ⟨f0, hf0, rfl⟩, rfl⟩
        have h1 := hx _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, hf_mem, rfl⟩)))
        rw [aeval_shiftN, aeval_restrictN_fin, hliftEq] at h1
        simpa [z] using h1
      have hrab := hx _ (List.mem_append_right _ List.mem_cons_self)
      simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, SystemOps.substEq, MvPolynomial.comp_aeval_apply, sub_eq_zero] at hrab
      rw [hgx] at hrab
      have hfn : (fun i : Fin w.N => MvPolynomial.aeval x (SystemOps.P (h.getD i.1 []))) =
          fun i : Fin w.N => MvPolynomial.aeval (Fin.append e z) (h0 i) := funext fun i => hget i x
      rw [hfn, w.act_target e z he hnz hze h0 hh0 g0 hg0, mul_zero] at hrab
      exact zero_ne_one hrab
  · rw [List.all_eq_true]
    intro p₁ hp₁
    obtain ⟨p₁0, hp₁0, hp₁x⟩ := hphi_mem p₁ hp₁
    rw [List.all_eq_true]
    intro h hh
    obtain ⟨h0, hh0, hlen, hget⟩ := hact_mem h hh
    rw [List.all_eq_true]
    intro p₂ hp₂
    obtain ⟨p₂0, hp₂0, hp₂x⟩ := hphi_mem p₂ hp₂
    rw [List.all_eq_true]
    intro sys hsys
    obtain ⟨mPoly, hmP, rfl⟩ := List.mem_map.mp hsys
    cases hf : fSys _
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := (hfSys _).mp hf
      set p₁z : TriplePoly := (shiftN 3 w.N p₁.1, shiftN 3 w.N p₁.2.1, shiftN 3 w.N p₁.2.2)
      set p₂h : TriplePoly := (SystemOps.subAll h p₂.1, SystemOps.subAll h p₂.2.1, SystemOps.subAll h p₂.2.2)
      set chain := mulChainSys (fromRatF w.A) (fromRatF w.B) w.m (12 + 3 * w.N) (varP 0, varP 1, varP 2)
      let e : Fin 3 → K := fun j => x j.1
      let z : Fin w.N → K := fun i => x (3 + i.1)
      have he : OnE w.A w.B e := by
        refine ⟨?_, ?_⟩
        · obtain ⟨j, hj⟩ := nonzeroEq_imp_exists_ne_zero
            (hx _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
          fin_cases j
          · exact Or.inl (by simpa [e, P_varP] using hj)
          · exact Or.inr (Or.inl (by simpa [e, P_varP] using hj))
          · exact Or.inr (Or.inr (by simpa [e, P_varP] using hj))
        · have hw1 := hx _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ List.mem_cons_self))))
          rw [aeval_weierProjEq hA hB, value_fromRatF, value_fromRatF, sub_eq_zero] at hw1
          simpa [e, evalTriple, P_varP] using hw1
      have hnz : ∃ i : Fin w.N, z i ≠ 0 :=
        aeval_varList_nonzero (hx _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      have hze : ∀ g0 ∈ w.eqs, MvPolynomial.aeval z g0 = 0 := by
        intro g0 hg0
        have hg_mem : restrictN w.N (liftEq g0) ∈ eqs :=
          List.mem_map.mpr ⟨liftEq g0, List.mem_map.mpr ⟨g0, hg0, rfl⟩, rfl⟩
        have h1 := hx _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hg_mem, rfl⟩)))))
        rw [aeval_shiftN, aeval_restrictN_fin, hliftEq] at h1
        simpa [z] using h1
      have hp₁z_eq : evalTriple x p₁z = fun j : Fin 3 => MvPolynomial.aeval z (p₁0 j) := by
        have h1 := hp₁x (fun i => if i < w.N then x (3 + i) else 0)
        have hfn : (fun i : Fin w.N => if i.1 < w.N then x (3 + i.1) else 0) = z := by
          funext i; simp [z, i.2]
        rw [hfn] at h1
        rw [← h1]
        ext j; fin_cases j <;> simp only [evalTriple, p₁z, aeval_shiftN, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
      have hp₂h_eq : evalTriple x p₂h =
          fun j : Fin 3 => MvPolynomial.aeval (fun i : Fin w.N => MvPolynomial.aeval (Fin.append e z) (h0 i)) (p₂0 j) := by
        have h1 := hp₂x (fun i => MvPolynomial.aeval x (SystemOps.P (h.getD i [])))
        have hfn : (fun i : Fin w.N => MvPolynomial.aeval x (SystemOps.P (h.getD i.1 []))) =
            fun i : Fin w.N => MvPolynomial.aeval (Fin.append e z) (h0 i) := funext fun i => hget i x
        rw [hfn] at h1
        rw [← h1]
        ext j; fin_cases j <;> simp only [evalTriple, p₂h, SystemOps.substEq,
          MvPolynomial.comp_aeval_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
      have hp₁_on : OnE w.A w.B (fun j : Fin 3 => MvPolynomial.aeval z (p₁0 j)) := by
        refine ⟨?_, w.phi_target z hnz hze p₁0 hp₁0⟩
        obtain ⟨j, hj⟩ := nonzeroEq_imp_exists_ne_zero
          (hx _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))
        fin_cases j
        · exact Or.inl (by simpa [← evalTriple_0, hp₁z_eq] using hj)
        · exact Or.inr (Or.inl (by simpa [← evalTriple_1, hp₁z_eq] using hj))
        · exact Or.inr (Or.inr (by simpa [← evalTriple_2, hp₁z_eq] using hj))
      have hh_nz : ∃ i : Fin w.N, MvPolynomial.aeval (Fin.append e z) (h0 i) ≠ 0 := by
        obtain ⟨i, hi⟩ := nonzeroEq_imp_exists_ne_zero
          (hx _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        have hiN : i.1 < w.N := hlen ▸ i.2
        refine ⟨⟨i.1, hiN⟩, ?_⟩
        rw [← hget ⟨i.1, hiN⟩ x, List.getD_eq_getElem _ _ i.2]
        exact hi
      have hheqs : ∀ g0 ∈ w.eqs,
          MvPolynomial.aeval (fun i : Fin w.N => MvPolynomial.aeval (Fin.append e z) (h0 i)) g0 = 0 :=
        fun g0 hg0 => w.act_target e z he hnz hze h0 hh0 g0 hg0
      have hp₂_on : OnE w.A w.B (fun j : Fin 3 =>
          MvPolynomial.aeval (fun i : Fin w.N => MvPolynomial.aeval (Fin.append e z) (h0 i)) (p₂0 j)) := by
        refine ⟨?_, w.phi_target _ hh_nz hheqs p₂0 hp₂0⟩
        obtain ⟨j, hj⟩ := nonzeroEq_imp_exists_ne_zero
          (hx _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
        fin_cases j
        · exact Or.inl (by simpa [← evalTriple_0, hp₂h_eq] using hj)
        · exact Or.inr (Or.inl (by simpa [← evalTriple_1, hp₂h_eq] using hj))
        · exact Or.inr (Or.inr (by simpa [← evalTriple_2, hp₂h_eq] using hj))
      have hdiscF : 4 * value (fromRatF w.A) ^ 3 + 27 * value (fromRatF w.B) ^ 2 ≠ 0 := by
        rwa [value_fromRatF, value_fromRatF]
      have hEllF : (shortEF K (value (fromRatF w.A)) (value (fromRatF w.B))).IsElliptic := by
        simpa only [value_fromRatF] using hEllK
      have hg_tr : evalTriple x (varP 0, varP 1, varP 2) = e := by
        ext j; fin_cases j <;> simp [evalTriple, P_varP, e]
      have hg_on : OnE (value (fromRatF w.A)) (value (fromRatF w.B)) (evalTriple x (varP 0, varP 1, varP 2)) := by
        rw [value_fromRatF, value_fromRatF, hg_tr]; exact he
      obtain ⟨hGm_on, hGm_eq⟩ := mulChainSys_sound (F := K) hA hB hdiscF w.hm (12 + 3 * w.N)
        (varP 0, varP 1, varP 2) x hg_on (fun q hq => hx q (List.mem_append_left _ (List.mem_append_right _ hq)))
      have heq_w := w.act_equiv p₁0 hp₁0 h0 hh0 p₂0 hp₂0 e z he hnz hze hp₁_on hh_nz hp₂_on
      have hGm_on' : OnE w.A w.B (evalTriple x chain.2.1) := by
        rwa [value_fromRatF, value_fromRatF] at hGm_on
      have hGm_eq' : ofProjE (F := K) (A := w.A) (B := w.B) (evalTriple x chain.2.1) hGm_on' =
          w.m • ofProjE (F := K) (A := w.A) (B := w.B) e he := by
        have hA_val : value (fromRatF w.A) = w.A := value_fromRatF w.A
        have hB_val : value (fromRatF w.B) = w.B := value_fromRatF w.B
        revert hGm_eq hGm_on hg_on hEllF
        rw [hA_val, hB_val]
        intro hEllF' hg_on' hGm_on'' hGm_eq''
        rw [ofProjE_congr hg_tr hg_on' he] at hGm_eq''
        exact hGm_eq''
      have hadd_eq : ofProjE (F := K) (A := w.A) (B := w.B) (evalTriple x p₁z) (hp₁z_eq.symm ▸ hp₁_on) +
          ofProjE (F := K) (A := w.A) (B := w.B) (evalTriple x chain.2.1) hGm_on' =
          ofProjE (F := K) (A := w.A) (B := w.B) (evalTriple x p₂h) (hp₂h_eq.symm ▸ hp₂_on) := by
        rw [ofProjE_congr hp₁z_eq _ hp₁_on, hGm_eq', ofProjE_congr hp₂h_eq _ hp₂_on]
        exact heq_w.symm
      obtain ⟨hsp1, hsp2⟩ := (addLaw_complete hdisc (hp₁z_eq.symm ▸ hp₁_on) hGm_on' (hp₂h_eq.symm ▸ hp₂_on)).mpr hadd_eq
      have hm0 : MvPolynomial.aeval x (SystemOps.P mPoly) = 0 := by
        rcases List.mem_append.mp hmP with hm1 | hm2
        · refine (all_sameProj3Polys_iff x _ p₂h).mpr ?_ mPoly hm1
          rw [evalTriple_addLaw1Poly hA hB, value_fromRatF, value_fromRatF]
          exact hsp1
        · refine (all_sameProj3Polys_iff x _ p₂h).mpr ?_ mPoly hm2
          rw [evalTriple_addLaw2Poly hA hB, value_fromRatF, value_fromRatF]
          exact hsp2
      have hrab := hx _ (List.mem_append_right _ List.mem_cons_self)
      simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, hm0, mul_zero, zero_sub] at hrab
      exact neg_ne_zero.mpr one_ne_zero hrab
  · rw [List.all_eq_true]
    intro pc hpc
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hpc
    exact hR_on p hp
  · rw [hcos_fst, pairwiseBool_eq_true_iff]
    exact hR_pair.imp fun {a b} hab => by simp [hab]
  · rw [decide_eq_true_eq]
    have hlen : cosetReps.length = R.length := by simp [cosetReps]
    rw [hlen, hR_len]
  · rw [List.all_eq_true]
    intro pc hpc
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hpc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨by simp, fun k hk => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
    exact hchartHs p hp ⟨k, hk⟩

theorem genus_one_infinity_decision
    {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} (hrc : Computable r)
    (hr : ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point)
    (hYes : ∀ l, one l → (Z l).Infinite → YesSpec l)
    (hNo : ∀ l, one l → (Z l).Finite → NoASpec l ∨ NoBSpec l) :
    ∃ f : T →. Bool, Partrec f ∧ ∀ l, one l → ∃ b ∈ f l, (b = true ↔ (Z l).Infinite) := by
  obtain ⟨fSys, hfSysC, hfSys⟩ := Conjectures.CenterManuscripts.SystemAlgebraicDecision
  obtain ⟨f, hfP, hf⟩ := dovetail3
    (computable_checkYes hrc hfSysC)
    (computable_checkNoA hrc hfSysC)
    (computable_checkNoB hrc hfSysC)
  refine ⟨f, hfP, fun l hl => ?_⟩
  have hcov : (∃ c, checkYes r fSys l c = true) ∨
      (∃ c, checkNoA r fSys l c = true) ∨ (∃ c, checkNoB r fSys l c = true) := by
    by_cases hinf : (Z l).Infinite
    · exact Or.inl (checkYes_complete hr hfSys (hYes l hl hinf))
    · have hfin : (Z l).Finite := Set.not_infinite.mp hinf
      rcases hNo l hl hfin with hA | hB
      · exact Or.inr (Or.inl (checkNoA_complete hr hfSys hl.1 hA))
      · exact Or.inr (Or.inr (checkNoB_complete hr hfSys hB))
  obtain ⟨b, hb, hspec⟩ := hf l hcov
  refine ⟨b, hb, ?_⟩
  constructor
  · intro hb_true
    obtain ⟨c, hc⟩ := hspec.1 hb_true
    exact checkYes_sound hr hfSys hc
  · intro hinf
    cases b with
    | true => rfl
    | false =>
      exfalso
      rcases hspec.2 rfl with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact hinf (checkNoA_sound hr hfSys hl.1 hc)
      · exact hinf (checkNoB_sound hr hfSys hl.1 hc)

theorem plane_infinity_detector_of_witnesses
    (hYes : ∀ l, one l → (Z l).Infinite → YesSpec l)
    (hNo : ∀ l, one l → (Z l).Finite → NoASpec l ∨ NoBSpec l) :
  (by
    classical
    exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); let R := ∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let M := ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧ ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l); R → M → ∃ f : List (ℤ × ℕ × ℕ) → Bool, Computable f ∧ ∀ l, (f l = true ↔ (Z l).Infinite)) := by
  intro poly' Z' W' R' high' M' hR hM
  obtain ⟨r, hrc, hr_cl⟩ := hR
  obtain ⟨b, _, hb⟩ := hM
  have hr_rat : ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point := by
    intro a ha
    have h1 := @hr_cl a ha
    exact h1.trans (finrank_inst_eq (W a) _ _)
  have hhigh_fin : ∀ l, high l → (Z l).Finite := by
    intro l hl
    obtain ⟨v, _, _, hv⟩ := hb l hl
    exact v.finite_toSet.subset fun u hu => (hv u).mpr hu
  have htest := Conjectures.CenterManuscripts.PlaneGenusOneTest
    Conjectures.CenterManuscripts.PlaneRationalityDecision
  have hg1 := genus_one_infinity_decision hrc hr_rat hYes hNo
  exact Conjectures.CenterManuscripts.PlaneInfiniteByGenus htest hhigh_fin hg1

end Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision
