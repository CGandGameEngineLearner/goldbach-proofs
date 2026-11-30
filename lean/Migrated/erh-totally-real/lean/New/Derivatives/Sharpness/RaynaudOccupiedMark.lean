import Lib.GroupScheme.Tate.LogDerivativeChain
import New.Derivatives.Sharpness.PurePowerOfChain
import New.Derivatives.Sharpness.ConjugateRaynaudRows
import New.Derivatives.Sharpness.FirstExitScaleNorms
import New.Derivatives.Sharpness.ScaledLogDerivIntegral
import New.Derivatives.Sharpness.FirstExitRowData

/-! # The occupied Tate coordinates at a marked prime -/

noncomputable section

open NumberField New Tate.LeadingCoefficient Tate.OccupiedRows Tate.CarryWeightMinimum Tate.ScaledMulPi
open ERH.VacuumDescent.CubicalFibreModel (cmPrimeResidue reducedCMEmbedding)
open scoped Classical

namespace ERH.GeometricSuppliers

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- Distinct Frobenius exponents below the residue degree give distinct embeddings.
Indeed the two monomials have degree below the size of the residue field. -/
private theorem frobRows_injective (σ : D.E →+* ℂ) {h : ℕ}
    (size : Fintype.card (𝓞 D.E ⧸ (placeOfEmb (ιₚ.comp σ)).asIdeal) = p ^ h) :
    Function.Injective (fun i : Fin h ↦ (cmFieldWord D.E p).g^[i.val] σ) := by
  intro i j eq
  let w := placeOfEmb (ιₚ.comp σ)
  let F := 𝓞 D.E ⧸ w.asIdeal
  let f := cmPrimeResidue p σ
  have powers (x : F) : x ^ p ^ i.val = x ^ p ^ j.val := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply f.injective
    rw [map_pow, map_pow]
    change reducedCMEmbedding p σ a ^ p ^ i.val = reducedCMEmbedding p σ a ^ p ^ j.val
    exact (reducedCMEmbedding_cmFieldWord_g_iterate σ i.val a).symm.trans
      ((congrArg (fun ρ ↦ reducedCMEmbedding p ρ a) eq).trans
        (reducedCMEmbedding_cmFieldWord_g_iterate σ j.val a))
  let X := (Polynomial.X : Polynomial F)
  have bound (i : Fin h) : p ^ i.val < Fintype.card F := by
    rw [size]
    exact Nat.pow_lt_pow_right hp.out.one_lt i.isLt
  have zero : X ^ p ^ i.val - X ^ p ^ j.val = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
    · intro x
      simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, id_eq, sub_eq_zero, X] using powers x
    · apply lt_of_le_of_lt (Polynomial.natDegree_sub_le ..)
      simpa only [X, Polynomial.natDegree_X_pow] using max_lt (bound i) (bound j)
  apply Fin.ext
  apply Nat.pow_right_injective hp.out.two_le
  simpa only [X, Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree (sub_eq_zero.mp zero)

/-- At an unramified marked prime the geometric weights in the finite-flat
presentation give the normalized non-exit row cost. -/
theorem markedRadius_eq_nonExitRowCost (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (τ : D.Φ) {r h : ℕ} (length : r = h) (n : ℕ) (hn : n < h) :
    CarryWeight.radius p r (fun m ↦
      ((Finset.univ.filter fun l : D.Φ ↦ ∀ a : 𝓞 D.E,
        reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ (m % r)).card : ℚ) /
          ((placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx ℤ : ℚ)) (n % h) =
      CarryWeight.radius p h (rowCost (fun m ↦ if m ∉ P.frobExitSet D.towerExp p τ then 1 else 0) 1) n := by
  subst r
  have hq := hp.out.coprime_iff_not_dvd.mp hcop
  have disc := ERH.not_dvd_discr_of_not_dvd_q₁ P hq
  have ram := ERH.ramificationIdx_eq_one_E_of_not_dvd P hq disc hd
    (placeOfEmb (ιₚ.comp (Φ τ))) (natCast_mem_placeOfEmb _)
  simp only [ram, Nat.cast_one, div_one, card_reducedCMEmbedding_eq_dbar hq disc hd τ,
    Nat.mod_eq_of_lt hn, CarryWeight.radius, rowCost, Nat.mod_mod]

/-- The occupied coordinates embed in the actual CM type, with the top of row zero
at the original mark. The embedding works for every choice of the row scalars
having the geometric norms. -/
theorem exists_occupiedMark_scales (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d) (τ : D.Φ) :
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let h := w.asIdeal.inertiaDeg ℤ
    let d (n : ℕ) := if n ∉ P.frobExitSet D.towerExp p τ then 1 else 0
    ∃ (emb : Coord h d ↪ D.Φ) (s₀ : Occ h d), s₀.1.val = 0 ∧ emb (top s₀) = τ ∧
      (∀ x, Φ (emb x) = (cmFieldWord D.E p).g^[x.1.val] (Φ τ)) ∧
      ∀ t : ℕ → ℂ_[p], (∀ r < h, 0 < d r →
        ‖t r‖ = (p : ℝ) ^ (-(CarryWeight.radius p h (rowCost d 1) r : ℝ))) →
        ∀ x, ‖actualVarpi D p hcop hd (emb x)‖ = ‖lam t (p : ℂ_[p]) x‖ := by
  intro w h d
  have hq := hp.out.coprime_iff_not_dvd.mp hcop
  have disc := ERH.not_dvd_discr_of_not_dvd_q₁ P hq
  have size : Fintype.card (𝓞 D.E ⧸ w.asIdeal) = p ^ h := by
    rw [← w.q_eq_pow_inertiaDeg (natCast_mem_placeOfEmb _), FinPlace.q,
      Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let W := cmFieldWord D.E p
  let E (x : Coord h d) : D.Φ := InfinitePlace.mk (W.g^[x.1.val] (Φ τ))
  have reads (x : Coord h d) : Φ (E x) = W.g^[x.1.val] (Φ τ) := by
    have hm : x.1.val ∉ P.frobExitSet D.towerExp p τ := by
      intro bad
      have lt := x.2.isLt
      simp [d, bad] at lt
    exact ((cmFieldWord_mark_iterate_iff hq disc hd τ x.1.val).2 hm).symm
  have inj : Function.Injective E := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have ij : i = j := frobRows_injective (D := D) (Φ τ) size
      ((reads ⟨i,a⟩).symm.trans ((congrArg Φ eq).trans (reads ⟨j,b⟩)))
    subst j
    congr 1
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    by_cases ex : i.val ∈ P.frobExitSet D.towerExp p τ <;> simp [d, ex] at ha hb
    omega
  have orig : W.mark (Φ τ) := ((cmFieldWord_markEquiv D.E p).symm τ).2
  have noexit := (cmFieldWord_mark_iterate_iff hq disc hd τ 0).1 orig
  let s₀ : Occ h d := ⟨⟨0,w.asIdeal.inertiaDeg_pos ℤ⟩, by simp [d,noexit]⟩
  refine ⟨⟨E,inj⟩,s₀,rfl,PlaceEmbedding.mk_Φ τ,reads,fun t ht ↦ ?_⟩
  exact norm_actualVarpi_eq_norm_lam (w.asIdeal.inertiaDeg_pos ℤ) hcop hd τ
    (cmFieldWord_period_of_residue_card P hq hd disc (Φ τ) size)
    (fun _ _ hn ↦ ite_eq_left hn) (fun _ _ hn ↦ ite_eq_right (not_not_intro hn)) ht reads


open CategoryTheory AlgebraicGeometry CommRingCat Matrix MvPowerSeries New.Space New.Variety New.Raynaud
open ERH.VacuumDescent.CubicalFibreModel CharacterChartAlgebra Tate.FormalInverse Tate.Evaluation
open scoped MonoidalCategory

attribute [local instance] geometricChartAlgebra

/-- Both marked kernels of an exit interval on the joint model. The occupied coordinate
at its start reads the given mark, and its end reads the partner at the stated distance. -/
private theorem exists_tateIntegralData_with_rows
    (J : ERH.JointStageRealization P D.towerExp) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (frame : HasCubicalFrameAt (D := D) J.model p)
    (hint : ∀ i j, ‖jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) i j‖ ≤ 1)
    (hdet : ‖(jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))).det‖ = 1)
    (scaled : ∀ i e, ‖coeff e (rescale (actualVarpi D p hcop hd)
      ((J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)))‖ ≤ 1)
    (τ : D.Φ) {distance : ℕ} (positive : 1 ≤ distance)
    (exits : ∀ n, 1 ≤ n → n ≤ distance → n ∈ P.frobExitSet D.towerExp p τ) :
    ∃ E : UnramifiedTateIntegralData J.model p hcop hd (P.partner D.towerExp p distance τ),
      E.dd = distance ∧ E.emb (top E.s₀) = τ ∧
        Function.IsPeriodicPt (cmFieldWord D.E p).g E.h (Φ τ) ∧
        (∀ n, E.dbar n = if n ∉ P.frobExitSet D.towerExp p τ then 1 else 0) ∧
        ∀ x, Φ (E.emb x) = (cmFieldWord D.E p).g^[x.1.val] (Φ τ) := by
  let G := J.chartStage.toIntegralCMStage P D.towerExp
  let := G.action
  let V := valRingCp p
  let Xc := fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)
  let σ := (cmFieldWord D.E p).c (Φ τ)
  let w := placeOfEmb (ιₚ.comp (Φ τ))
  let w' := placeOfEmb (ιₚ.comp σ)
  let β := P.partner D.towerExp p distance τ
  have exit := exits distance positive le_rfl
  have hq := hp.out.coprime_iff_not_dvd.mp hcop
  have disc := ERH.not_dvd_discr_of_not_dvd_q₁ P hq
  obtain ⟨Y,hY,ξ,y,_,_,_,_,_,quotients,adj,killp,smallX,smallY,zero,law,_,_,_,phase,_⟩ :=
    JointStageRealization.exists_pairedFirstExitWitness J hcop hd frame τ exit
  let order (a : 𝓞 D.E) := coordinates (formalOrderPullback hY V a)
  let Sp := order (p : 𝓞 D.E)
  have center (c : 𝓞 D.E) (i) : constantCoeff (order c i) = 0 := by
    change constantCoeff (((formalOrderPullback hY V c) (MvPowerSeries.X i)).map V.subtype) = 0
    rw [constantCoeff_map,formalOrderPullback_center,map_zero]
  have integral (c : 𝓞 D.E) (i) (e) : ‖coeff e (order c i)‖ ≤ 1 :=
    Tate.CpCharacterValuation.norm_coeff_map_le_one _ _
  have xp (i : D.Φ) : (Sp i).subst Xc = rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) (Xc i) := by
    have weights : (fun j : D.Φ ↦ ιₚ (Φ j ((p : 𝓞 D.E) : D.E))) = fun _ : D.Φ ↦ (p : ℂ_[p]) := by
      funext j
      simp
    rw [← weights]
    exact (adj (p : 𝓞 D.E)).1 i
  obtain ⟨qx,qy⟩ := quotients (Or.inr ⟨hint,hdet⟩)
  obtain ⟨rx,Hx,Tx,ζx,lx,ax,actsX,_,_,_,allX,valX,_,_,cardX,rootX,inv₁,inv₂,tameX,piX,
    labelX,gradX,testsX,killX,fixX,radX⟩ := qx
  obtain ⟨r,Hy,Ty,ζy,ly,ay,actsY,iterY,limY,rowLim,_,valY,_,_,cardY,rootY,_,_,tameY,piY,
    labelY,_,testsY,killY,fixY,radY⟩ := qy
  have starw : w' = star w := (ERH.placeOfEmb_partner_eq_conjugate_reference P hq hd disc τ exit).symm.trans
    (ERH.placeOfEmb_partner_of_mem_frobExitSet P hq disc hd τ exit)
  have eqLen : rx = r := Subtype.ext (ERH.raynaud_cycle_length_eq_of_conjugate P starw cardY cardX).symm
  subst rx
  let πx := ax ^ Fintype.card (𝓞 D.E ⧸ w'.asIdeal)ˣ - 1
  let πy := ay ^ Fintype.card (𝓞 D.E ⧸ w.asIdeal)ˣ - 1
  let d (n : ℕ) := if n ∈ P.frobExitSet D.towerExp p τ then 1 else 0
  let db (n : ℕ) := if n ∉ P.frobExitSet D.towerExp p τ then 1 else 0
  let s : Fin (r : ℕ) := ⟨distance % (r : ℕ),Nat.mod_lt _ r.pos⟩
  have hperiod := ERH.cmFieldWord_period_of_residue_card P hq hd disc (Φ τ) cardY
  have length : (r : ℕ) = w.asIdeal.inertiaDeg ℤ :=
    ERH.raynaud_length_eq_marked_inertiaDeg P hq hd disc τ none cardY
  have embExists := exists_occupiedMark_scales (D := D) hcop hd τ
  change ∃ (emb : Coord (w.asIdeal.inertiaDeg ℤ) db ↪ D.Φ) (s₀ : Occ _ db), _ at embExists
  rw [← length] at embExists
  obtain ⟨emb,s₀,atZero,topEq,read,scales⟩ := embExists
  have countsX (j : Fin r) : (Finset.univ.filter fun l ↦ lx l = some j).card = d j := by
    simp only [labelX]
    exact ERH.card_reducedCMEmbedding_conjugate_eq_exit P hq hd disc τ j
  have countsY (j : Fin r) : (Finset.univ.filter fun l ↦ ly l = some j).card = db j := by
    simp only [labelY]
    exact card_reducedCMEmbedding_eq_dbar hq disc hd τ j
  have actY (x : Coord (r : ℕ) db) : ly (emb x) = some x.1 := (labelY _ _).2 (fun a ↦ by
    rw [read]; exact ERH.reducedCMEmbedding_cmFieldWord_g_iterate _ _ _)
  have outside (l : D.Φ) (absent : l ∉ Set.range emb) : ly l = none := by
    cases eq : ly l with
    | none => rfl
    | some j =>
      have pos : 0 < db j := by
        rw [← countsY]
        exact Finset.card_pos.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩
      let x : Coord (r : ℕ) db := ⟨j,⟨0,pos⟩⟩
      have same := ERH.eq_of_reducedCMEmbedding_eq P hq disc hd fun a ↦
        ((labelY _ _).mp (actY x) a).trans (((labelY _ _).mp eq a).symm)
      exact (absent ⟨x,by simpa only [PlaceEmbedding.mk_Φ] using congrArg InfinitePlace.mk same⟩).elim
  have piVal (v : FinPlace D.E) (above : (p : 𝓞 D.E) ∈ v.asIdeal) :
      (p : ℝ) ^ (-(1 / (v.asIdeal.ramificationIdx ℤ : ℝ))) = ‖(p : ℂ_[p])‖ := by
    have hu := ERH.ramificationIdx_eq_one_E_of_not_dvd P hq disc hd v above
    simp [hu,Real.rpow_neg_one,New.norm_p_eq_inv]
  have rowX := (labelX β s).2 (ERH.reducedCMEmbedding_partner_conjugate_mod P hq hd disc τ exit cardX)
  have radX' (j : Fin r) : ‖eval ξ (Hx j)‖ = (p : ℝ) ^ (-(CarryWeight.radius p r (rowCost d 1) j.val : ℝ)) := by
    rw [radX]
    have hu := ERH.ramificationIdx_eq_one_E_of_not_dvd P hq disc hd w' (natCast_mem_placeOfEmb _)
    simp only [ERH.card_reducedCMEmbedding_conjugate_eq_exit P hq hd disc τ,hu,Nat.cast_one,div_one,
      CarryWeight.radius,rowCost,d,Nat.mod_mod,w',σ]
  have radY' (j : Fin r) : ‖eval (y 1) (Hy j)‖ = (p : ℝ) ^ (-(CarryWeight.radius p r (rowCost db 1) j.val : ℝ)) := by
    rw [radY,← markedRadius_eq_nonExitRowCost (D := D) hcop hd τ (r := r) rfl j j.isLt,Nat.mod_eq_of_lt j.isLt]
  let t (n : ℕ) := eval (y 1) (Hy ⟨n % r,Nat.mod_lt _ r.pos⟩)
  have rates (j : ℕ) (hj : j < r) (_ : 0 < db j) :
      ‖t j‖ = (p : ℝ) ^ (-(CarryWeight.radius p r (rowCost db 1) j : ℝ)) := by
    simpa [t,Nat.mod_eq_of_lt hj] using radY' (⟨j,hj⟩ : Fin r)
  let value (l : D.Φ) := (ly l).elim 0 (fun j ↦ ζy ^ p ^ j.val)
  let weight (l : D.Φ) := ιₚ (Φ l (ay : D.E))
  let u₀ := ιₚ (Φ β ((star ay : 𝓞 D.E) : D.E))
  have adjCol : jac (order (star ay)) *ᵥ (fun i ↦ jac Xc i β) = u₀ • (fun i ↦ jac Xc i β) := by
    funext i
    have h := congrFun (congrFun (allX (star ay)) i) β
    rw [Matrix.mul_diagonal] at h
    simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,
      mul_comm u₀] using h
  have adjRow : reducedCMEmbedding p (Φ β) (star ay) = reducedCMEmbedding p (Φ τ) ay ^ p ^ s.val := by
    have h := ERH.reducedCMEmbedding_partner_conjugate_mod P hq hd disc τ exit cardX (star ay)
    rw [ERH.reducedCMEmbedding_cmFieldWord_c,star_star] at h
    exact h
  have gap (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ distance) : n % (r : ℕ) ∈ P.frobExitSet D.towerExp p τ :=
    (ERH.mem_frobExitSet_mod P hq disc hd τ hperiod n).mp (exits n lo hi)
  have radPartner := ERH.radius_partner_eq_carryWeight P hq disc hd τ r.pos hperiod exit
    (d := d) (fun _ _ ↦ rfl)
  obtain ⟨W,_,wint,adjW⟩ := (adj ay).2
  refine ⟨{
    h := r, hh := r.pos, dd := distance, hdd := positive, d := d, dbar := db
    hdual := fun j _ ↦ by by_cases ex : j ∈ P.frobExitSet D.towerExp p τ <;> simp [d,db,ex]
    Sp := Sp, hSp := integral _, hSp0 := center _, hXp := xp
    Sεx := Tx, Sπx := order πx, hSεx := actsX.tame_integral, hSεx0 := actsX.tame_center
    hSπx := actsX.pi_integral, hSπx0 := actsX.pi_center, hεqx := actsX.periodic
    hπεx := actsX.pi_tame, hpεx := actsX.p_tame, hpπx := actsX.p_pi
    ζx := ζx, hζx := rootX, hgenx := Hx, hgenx1 := actsX.integral, hgenx0 := actsX.center
    hhomx := actsX.homogeneous, κx := D.Φ, Vx := jac Xc, Wx := (jac Xc)⁻¹
    hVWx := inv₁, hWVx := inv₂, labx := lx, ϑx := fun l ↦ ιₚ (Φ l (πx : D.E))
    hεVx := tameX, hπVx := piX, hcardx := countsX
    hθx := fun l hl ↦ (valX l hl).trans (piVal w' (natCast_mem_placeOfEmb _))
    𝒩x := {jac (order πx)}, hK1x := testsX.rows, hK2x := testsX.projectors
    ξx := ξ, hξx := smallX, hξxπ := killX, hξxε := fixX, hxs := fun j _ ↦ radX' j, hξxp := killp
    k := β, s := s, hk := rowX, hVk := fun i ↦ hint i β, hgk := gradX _ _ rowX
    y := y, hy := smallY, hy0 := zero, hyS := law, hN := phase
    Sεy := Ty, Sπy := order πy, hSεy := actsY.tame_integral, hSεy0 := actsY.tame_center
    hSπy := actsY.pi_integral, hSπy0 := actsY.pi_center, hεqy := actsY.periodic
    hπεy := actsY.pi_tame, hpεy := actsY.p_tame, hpπy := actsY.p_pi
    ζy := ζy, hζy := rootY, hgeny := Hy, hgeny1 := actsY.integral, hgeny0 := actsY.center
    hhomy := actsY.homogeneous, κy := D.Φ, Vy := jac Xc, Wy := (jac Xc)⁻¹
    hVWy := inv₁, hWVy := inv₂, laby := ly, ϑy := fun l ↦ ιₚ (Φ l (πy : D.E))
    hεVy := tameY, hπVy := piY, hcardy := countsY
    hθy := fun l hl ↦ (valY l hl).trans (piVal w (natCast_mem_placeOfEmb _))
    𝒩y := {jac (order πy)}, hK1y := testsY.rows, hK2y := testsY.projectors
    hyπ := killY, hyε := fixY, hys := fun j _ ↦ radY' j
    Sb := order ay, Sb' := order (star ay), hSb_int := integral _, hSb0 := center _, hSb'0 := center _
    c_lim := ‖(p : ℂ_[p])‖, hc0 := norm_nonneg _, hc1 := New.norm_p_lt_one
    q_lim := p ^ (r : ℕ), hlim_Sb := iterY, w₀ := weight
    hw₀ := fun l ↦ norm_ringOfIntegers_le (ιₚ.comp (Φ l)) ay, hXSb := (adj ay).1
    emb := emb, hemb := emb.injective, s₀ := s₀, ev := value
    hev1 := fun x ↦ by simp [value,actY x], hev0 := fun i h ↦ by simp [value,outside i h]
    hw_lim := limY, u₀ := u₀, hu₀ := norm_ringOfIntegers_le (ιₚ.comp (Φ β)) (star ay)
    hSb'_eig := adjCol, hfree := fun n lo hi ↦ by simp [atZero,db,gap n lo hi]
    hu_lim := by simpa only [atZero,Nat.zero_add] using rowLim (Φ β) (star ay) s.val adjRow
    hAdjUnit := fun Q U h ↦ ⟨W,wint,adjW Q U h⟩, hrow := by simp [s,atZero]
    t := t, ht := rates, htlam := scales t rates, hXt := scaled
    hrad_eq := by simpa only [atZero,Nat.zero_add] using radPartner
    hcol := fun _ ↦ rfl },rfl,topEq,hperiod,fun _ ↦ rfl,read⟩


/-- Both marked kernels of an exit interval on the joint model. The occupied coordinate
at its start reads the given mark, and its end reads the partner at the stated distance. -/
theorem JointStageRealization.exists_tateIntegralData_at_partner
    (J : ERH.JointStageRealization P D.towerExp) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (frame : HasCubicalFrameAt (D := D) J.model p)
    (hint : ∀ i j, ‖jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) i j‖ ≤ 1)
    (hdet : ‖(jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))).det‖ = 1)
    (scaled : ∀ i e, ‖coeff e (rescale (actualVarpi D p hcop hd)
      ((J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)))‖ ≤ 1)
    (τ : D.Φ) {distance : ℕ} (positive : 1 ≤ distance)
    (exits : ∀ n, 1 ≤ n → n ≤ distance → n ∈ P.frobExitSet D.towerExp p τ) :
    ∃ E : UnramifiedTateIntegralData J.model p hcop hd (P.partner D.towerExp p distance τ),
      E.dd = distance ∧ E.emb (top E.s₀) = τ := by
  obtain ⟨E,dd,mark,_⟩ := exists_tateIntegralData_with_rows J hcop hd frame hint hdet scaled τ positive exits
  exact ⟨E,dd,mark⟩

/-- Read every occupied predecessor at its full distance, including later
revolutions. Every marked starting point reaching the given row occurs with
that exact distance. -/
private theorem occupiedPredecessors {h : ℕ} {d : ℕ → ℕ} (μ : Occ h d → D.Φ)
    (step : ∀ s, (cmFieldWord D.E p).g^[gap s] (Φ (μ (prevPerm s))) = Φ (μ s))
    (between : ∀ s k, 0 < k → k < gap s →
      ¬(cmFieldWord D.E p).mark ((cmFieldWord D.E p).g^[k] (Φ (μ (prevPerm s)))))
    (s : Occ h d) :
    let σ (n : ℕ) := (prevPerm : Equiv.Perm (Occ h d))^[n] s
    let δ (n : ℕ) := ∑ i ∈ Finset.range n, gap (σ i)
    (∀ n, (cmFieldWord D.E p).g^[δ n] (Φ (μ (σ n))) = Φ (μ s)) ∧
      ∀ (τ : D.Φ) k, (cmFieldWord D.E p).g^[k] (Φ τ) = Φ (μ s) →
        ∃ n, μ (σ n) = τ ∧ δ n = k := by
  let W := cmFieldWord D.E p
  let prev := (prevPerm : Equiv.Perm (Occ h d))
  let dist (s : Occ h d) (n : ℕ) := ∑ i ∈ Finset.range n, gap (prev^[i] s)
  have cons (s : Occ h d) (n : ℕ) : dist s (n+1) = gap s + dist (prev s) n := by
    simp only [dist, Finset.sum_range_succ', Function.iterate_succ_apply, Function.iterate_zero_apply, add_comm]
  constructor
  · intro n
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      change W.g^[dist s (n+1)] (Φ (μ (prev^[n+1] s))) = Φ (μ s)
      rw [cons,Function.iterate_succ_apply,Function.iterate_add_apply,ih (prev s),step]
  · intro τ k
    induction k using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      intro reach
      by_cases hz : k = 0
      · subst k
        exact ⟨0,by simpa only [Function.iterate_zero_apply,PlaceEmbedding.mk_Φ] using (congrArg InfinitePlace.mk reach).symm,rfl⟩
      have hg := (gap_spec s).1
      have ge : gap s ≤ k := by
        by_contra! lt
        have eq : W.g^[gap s - k] (Φ (μ (prev s))) = Φ τ := by
          apply W.g.injective.iterate k
          rw [← Function.iterate_add_apply,show k + (gap s - k) = gap s by omega,step,reach]
        apply between s (gap s - k) (by omega) (by omega)
        rw [eq]
        exact ((cmFieldWord_markEquiv D.E p).symm τ).2
      have sub : W.g^[k - gap s] (Φ τ) = Φ (μ (prev s)) := by
        apply W.g.injective.iterate (gap s)
        rw [← Function.iterate_add_apply,show gap s + (k - gap s) = k by omega,step,reach]
      obtain ⟨n,mark,length⟩ := ih (k-gap s) (by omega) (prev s) sub
      refine ⟨n+1,?_,?_⟩
      · exact (congrArg (fun x ↦ μ x) (Function.iterate_succ_apply prev n s)).trans mark
      · change dist s (n+1) = k
        change dist (prev s) n = k - gap s at length
        rw [cons,length]
        omega

private theorem physicalPartnerReading
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d) {τ : D.Φ} {e : ℕ}
    (exit : e ∈ P.frobExitSet D.towerExp p τ) :
    Φ (P.partner D.towerExp p e τ) = (cmFieldWord D.E p).c ((cmFieldWord D.E p).g^[e] (Φ τ)) := by
  have hq := hp.out.coprime_iff_not_dvd.mp hcop
  have disc := ERH.not_dvd_discr_of_not_dvd_q₁ P hq
  have ex : e ∈ (cmFieldWord D.E p).exitTimes ((cmFieldWord_markEquiv D.E p).symm τ) := by
    rwa [ERH.cmFieldWord_exitTimes_eq_frobExitSet P hq disc hd τ]
  rw [← ERH.cmFieldWord_partner_eq_partner_of_mem_frobExitSet P hd τ exit]
  exact (((cmFieldWord D.E p).partner e _).2).symm.trans ((cmFieldWord D.E p).partner_val_of_mem_exitTimes ex)

/-- On any positive exit from the prescribed mark the integral Tate record
has exactly the predecessor distances used by the small-prime H1 mask. -/
theorem JointStageRealization.exists_tateIntegralData_at_exit
    (J : ERH.JointStageRealization P D.towerExp) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (frame : HasCubicalFrameAt (D := D) J.model p)
    (hint : ∀ i j, ‖jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) i j‖ ≤ 1)
    (hdet : ‖(jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))).det‖ = 1)
    (scaled : ∀ i e, ‖coeff e (rescale (actualVarpi D p hcop hd)
      ((J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)))‖ ≤ 1)
    (τ : D.Φ) {e : ℕ} (exit : e ∈ P.frobExitSet D.towerExp p τ) :
    ∃ E : UnramifiedTateIntegralData J.model p hcop hd (P.partner D.towerExp p e τ),
      let row (n : ℕ) := (prevPerm : Equiv.Perm (Occ E.h E.dbar))^[n] E.s₀
      let mark (n : ℕ) := E.emb (top (row n))
      let exp (n : ℕ) := E.dd + ∑ i ∈ Finset.range n, gap (row i)
      (∀ n, 0 < exp n ∧ exp n ∈ P.frobExitSet D.towerExp p (mark n) ∧
        P.partner D.towerExp p (exp n) (mark n) = P.partner D.towerExp p e τ) ∧
        ∃ n, mark n = τ ∧ exp n = e := by
  let W := cmFieldWord D.E p
  let last := W.g^[e] (Φ τ)
  have hq := hp.out.coprime_iff_not_dvd.mp hcop
  have disc := ERH.not_dvd_discr_of_not_dvd_q₁ P hq
  have unmarked : ¬W.mark last := fun m ↦ (cmFieldWord_mark_iterate_iff hq disc hd τ e).1 m exit
  have reachable : ∃ n : ℕ, ∃ i : D.Φ, W.g^[n] (Φ i) = last := ⟨e,τ,rfl⟩
  let dd := Nat.find reachable
  obtain ⟨j,ending⟩ := Nat.find_spec reachable
  change W.g^[dd] (Φ j) = last at ending
  have le : dd ≤ e := Nat.find_min' reachable ⟨τ,rfl⟩
  have marked (i : D.Φ) : W.mark (Φ i) := ((cmFieldWord_markEquiv D.E p).symm i).2
  have pos : 1 ≤ dd := by
    by_contra! hn
    have z : dd = 0 := by omega
    rw [z,Function.iterate_zero_apply] at ending
    exact unmarked (ending ▸ marked j)
  have exits (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ dd) : n ∈ P.frobExitSet D.towerExp p j := by
    by_contra missing
    have m := (cmFieldWord_mark_iterate_iff hq disc hd j n).2 missing
    apply Nat.find_min reachable (show dd-n < dd by omega)
    refine ⟨InfinitePlace.mk (W.g^[n] (Φ j)),?_⟩
    rw [show Φ (InfinitePlace.mk (W.g^[n] (Φ j))) = W.g^[n] (Φ j) from m.symm,
      ← Function.iterate_add_apply,Nat.sub_add_cancel hi]
    exact ending
  have partnerEq (i : D.Φ) (a : ℕ) (hi : a ∈ P.frobExitSet D.towerExp p i)
      (atLast : W.g^[a] (Φ i) = last) : P.partner D.towerExp p a i = P.partner D.towerExp p e τ := by
    have eq := (physicalPartnerReading hcop hd hi).trans ((congrArg W.c atLast).trans
      (physicalPartnerReading hcop hd exit).symm)
    simpa only [PlaceEmbedding.mk_Φ] using congrArg InfinitePlace.mk eq
  have same := partnerEq j dd (exits dd pos le_rfl) ending
  obtain ⟨E,dist,orig,per,db,read⟩ := exists_tateIntegralData_with_rows J hcop hd frame hint hdet scaled j pos exits
  rw [← same]
  refine ⟨E,?_⟩
  let μ (s : Occ E.h E.dbar) := E.emb (top s)
  have advance (s : Occ E.h E.dbar) (b : ℕ) : W.g^[b] (Φ (μ s)) =
      W.g^[(s.1.val+b) % E.h] (Φ j) := by
    rw [per.iterate_mod_apply,read,← Function.iterate_add_apply,add_comm]
    rfl
  have step (s : Occ E.h E.dbar) : W.g^[gap s] (Φ (μ (prevPerm s))) = Φ (μ s) := by
    rw [advance,read]
    change W.g^[(((s.1.val+E.h-gap s % E.h) % E.h + gap s) % E.h)] (Φ j) = W.g^[s.1.val] (Φ j)
    rw [prev_add_mod s.1.isLt (gap_spec s).2.1]
  have between (s : Occ E.h E.dbar) (b : ℕ) (lo : 0 < b) (hi : b < gap s) :
      ¬W.mark (W.g^[b] (Φ (μ (prevPerm s)))) := by
    rw [advance]
    intro m
    have ex := (cmFieldWord_mark_iterate_iff hq disc hd j _).1 m
    have empty := (gap_spec s).2.2.2 b lo hi
    change E.dbar (((prevPerm s).1.val + b) % E.h) = 0 at empty
    rw [db,ite_eq_left ex] at empty
    contradiction
  obtain ⟨all,coverage⟩ := occupiedPredecessors μ step between E.s₀
  have start : W.g^[e-dd] (Φ τ) = Φ (μ E.s₀) := by
    apply W.g.injective.iterate dd
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le le,show μ E.s₀ = j from orig,ending]
  obtain ⟨n,term,len⟩ := coverage τ (e-dd) start
  constructor
  · intro n
    let s := (prevPerm : Equiv.Perm (Occ E.h E.dbar))^[n] E.s₀
    let k := ∑ i ∈ Finset.range n, gap ((prevPerm : Equiv.Perm (Occ E.h E.dbar))^[i] E.s₀)
    have atLast : W.g^[E.dd+k] (Φ (μ s)) = last := by
      rw [dist,Function.iterate_add_apply,show W.g^[k] (Φ (μ s)) = Φ (μ E.s₀) from all n,
        show μ E.s₀ = j from orig,ending]
    have ex : E.dd + k ∈ P.frobExitSet D.towerExp p (μ s) := by
      by_contra missing
      have m := (cmFieldWord_mark_iterate_iff hq disc hd (μ s) _).2 missing
      exact unmarked (atLast ▸ m)
    exact ⟨by change 0 < E.dd + k; omega,ex,(partnerEq _ _ ex atLast).trans same.symm⟩
  · exact ⟨n,term,(congrArg₂ (· + ·) dist len).trans (Nat.add_sub_of_le le)⟩

/-- The same two marked kernels and the same global scalar populate the first-exit
record. The input on scaled Taylor coefficients uses the receiver's actual scales. -/
theorem JointStageRealization.nonempty_tateFirstExitData
    (J : ERH.JointStageRealization P D.towerExp) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (frame : HasCubicalFrameAt (D := D) J.model p)
    (hint : ∀ i j, ‖jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) i j‖ ≤ 1)
    (hdet : ‖(jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))).det‖ = 1)
    (scaled : ∀ i e, ‖coeff e (rescale (actualVarpi D p hcop hd)
      ((J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)))‖ ≤ 1)
    (τ : D.Φ) (exit : 1 ∈ P.frobExitSet D.towerExp p τ) :
    Nonempty (UnramifiedTateFirstExitData J.model p hcop hd τ) := by
  have gap (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 1) : n ∈ P.frobExitSet D.towerExp p τ := le_antisymm hi lo ▸ exit
  obtain ⟨E,dist,topMark⟩ := JointStageRealization.exists_tateIntegralData_at_partner J hcop hd
    frame hint hdet scaled τ le_rfl gap
  refine ⟨{ E with
    hemb_top := topMark
    hfree1 := E.hfree 1 le_rfl dist.ge
    hu_lim := ?_
    hrow := ?_
    hrad_eq := ?_ }⟩
  · simpa only [dist] using E.hu_lim
  · simpa only [dist] using E.hrow
  · simpa only [dist] using E.hrad_eq

/-- The cubical frame and the integral scaled Taylor series on the same odd
off-level model chart, read with its actual Jacobian. -/
private theorem frame_and_scaled_modelX
    (J : ERH.JointStageRealization P D.towerExp)
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (hint : ∀ i j, ‖jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) i j‖ ≤ 1)
    (hdet : ‖(jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))).det‖ = 1) :
    HasCubicalFrameAt (D := D) J.model p ∧ ∀ i e, ‖coeff e (rescale (actualVarpi D p hcop hd)
      ((J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)))‖ ≤ 1 := by
  let f := ιₚ (p := p) |>.comp J.model.K.val.toRingHom
  have mat : f.mapMatrix (jac J.model.X) = jac (fun i ↦ (J.model.X i).map f) := by
    ext i j
    simp [jac,coeff_map]
  have det : ‖f (jac J.model.X).det‖ = 1 := by rw [RingHom.map_det,mat]; exact hdet
  have entry i j : ‖f (coeff (Finsupp.single j 1) (J.model.X i))‖ ≤ 1 := by
    simpa only [jac,Matrix.of_apply,coeff_map] using hint i j
  exact ⟨JointStageRealization.hasCubicalFrameAt_of_coprime_ne_d hp3 hcop hd J hint hdet,
    JointStageRealization.norm_coeff_rescale_actualVarpi_X_le_one hp3 hcop hd J entry det⟩

/-- At an odd off-level first exit with good model Jacobian the actual scaled
derivative has an integral series and a unique least-degree unit coefficient.
The distinguished multi-index is p times the original mark. -/
theorem JointStageRealization.firstExit_scaledLogDeriv
    (J : ERH.JointStageRealization P D.towerExp)
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (good : p.Coprime J.exists_modelJacobian_clearer.choose ∨
      (∀ i j, ‖jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) i j‖ ≤ 1) ∧
      ‖(jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))).det‖ = 1)
    (τ : D.Φ) (exit : 1 ∈ P.frobExitSet D.towerExp p τ) :
    let S := scaledLogDeriv J.model (JointStageRealization.norm_constantCoeff_U_eq_one J p)
      (actualVarpi D p hcop hd) (actualKappa p) (P.partner D.towerExp p 1 τ)
    (∀ e, ‖coeff e S‖ ≤ 1) ∧ ‖coeff (Finsupp.single τ p) S‖ = 1 ∧
      ∀ e : D.Φ →₀ ℕ, e.degree ≤ (Finsupp.single τ p).degree →
        e ≠ Finsupp.single τ p → ‖coeff e S‖ < 1 := by
  obtain ⟨hint,hdet⟩ := good.elim (J.exists_modelJacobian_clearer.choose_spec.2 p) id
  obtain ⟨frame,scaled⟩ := frame_and_scaled_modelX J hp3 hcop hd hint hdet
  obtain ⟨E⟩ := JointStageRealization.nonempty_tateFirstExitData J hcop hd frame hint hdet scaled τ exit
  exact E.scaledLogDeriv_at_partner (JointStageRealization.norm_constantCoeff_U_eq_one J p) frame hint hdet

open Filter Topology Tate.LimitEndomorphism
open scoped MvPowerSeries.WithPiTopology

/-- When the conjugate prime of a direction occurs on no tangent column, a supported
order scalar contracts the entire formal chart. Its adjoint converges to one on that
direction. Both actions are read on the same integral origin chart. -/
theorem JointStageRealization.nonempty_tateEtaleCycleData
    (J : ERH.JointStageRealization P D.towerExp) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (scaled : ∀ i e, ‖coeff e (rescale (actualVarpi D p hcop hd)
      ((J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)))‖ ≤ 1)
    (j : D.Φ) (absent : ∀ l : D.Φ, placeOfEmb (ιₚ.comp (Φ l)) ≠
      placeOfEmb (ιₚ.comp ((Φ j).comp (starRingEnd D.E)))) :
    Nonempty (UnramifiedTateEtaleCycleData J.model p hcop hd j) := by
  let G := J.chartStage.toIntegralCMStage P D.towerExp
  let := G.action
  let V := valRingCp p
  let Xe := fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)
  let σ := (Φ j).comp (starRingEnd D.E)
  let w := placeOfEmb (ιₚ.comp σ)
  obtain ⟨Y,hY⟩ := J.exists_originScalarChart p
  let act (a : 𝓞 D.E) := coordinates (formalOrderPullback hY V a)
  have dil (a : 𝓞 D.E) (i) : (act a i).subst Xe = rescale (fun l ↦ ιₚ (Φ l (a : D.E))) (Xe i) :=
    J.orderChart_dilates_modelX p Y hY a i
  have center (a : 𝓞 D.E) (i) : constantCoeff (act a i) = 0 := by
    change constantCoeff (((formalOrderPullback hY V a) (MvPowerSeries.X i)).map V.subtype) = 0
    rw [constantCoeff_map,formalOrderPullback_center,map_zero]
  obtain ⟨c,limit⟩ := ERH.CMDieudonne.exists_placeIdempotent_seq_tendsto (p := p) w
  have close (φ : D.E →+* ℂ) := (limit φ).eventually (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨n,hn⟩ := (Filter.eventually_all.mpr close).exists
  let a := c n
  let weight (l : D.Φ) := ιₚ (Φ l (a : D.E))
  have contract (l : D.Φ) : ‖weight l‖ < 1 := by
    simpa [weight,a,Metric.mem_ball,dist_eq_norm,absent l,w,σ] using hn (Φ l)
  let u := ιₚ (Φ j ((star a : 𝓞 D.E) : D.E))
  have near : ‖u - 1‖ < 1 := by
    have h := hn σ
    have eq : u = ιₚ (σ (c n : D.E)) := by
      change ιₚ (Φ j (((star a : 𝓞 D.E) : D.E))) = ιₚ (Φ j (star (a : D.E)))
      rw [coe_star_ringOfIntegers]
    rw [eq]
    simpa only [Metric.mem_ball,dist_eq_norm,ite_eq_left (show placeOfEmb (ιₚ.comp σ) = w from rfl)] using h
  have huv := tendsto_pow_pow_of_norm_sub_one_lt near (dvd_refl p)
  have xe0 (i) : constantCoeff (Xe i) = 0 := by simp [Xe,J.model.hX₀]
  obtain ⟨_,Z,hZ,_,right,_,_⟩ := J.orderChart_inverse_matches p Y hY
  have reslim (i) : Tendsto (fun m : ℕ ↦ rescale (fun l ↦ weight l ^ p ^ m) (Xe i)) atTop (𝓝 0) := by
    have lim (l) := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (contract l)).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)
    have zero : rescale (0 : D.Φ → ℂ_[p]) (Xe i) = 0 := by rw [rescale_zero_apply,xe0,map_zero]
    rw [← zero]
    apply tendsto_pi_nhds.mpr
    intro e
    change Tendsto (fun m : ℕ ↦ coeff e (rescale (fun l ↦ weight l ^ p ^ m) (Xe i)))
      atTop (𝓝 (coeff e (rescale (0 : D.Φ → ℂ_[p]) (Xe i))))
    simp only [coeff_rescale,Finsupp.prod]
    exact (tendsto_finsetProd e.support (fun l _ ↦ (lim l).pow (e l))).mul_const _
  have iterlim (i) : Tendsto (fun m : ℕ ↦ iter (act a) (p ^ m) i) atTop (𝓝 0) := by
    have seq (m : ℕ) : iter (act a) (p ^ m) i = (rescale (fun l ↦ weight l ^ p ^ m) (Xe i)).subst Z := by
      rw [← Tate.ExponentialLimit.subst_iter_eq_rescale xe0 (center a) (dil a),
        subst_subst_cancel xe0 hZ right]
    simp_rw [seq]
    have lim := (New.continuous_subst_of_constantCoeff_eq_zero hZ).continuousAt.tendsto.comp (reslim i)
    rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hZ) (0 : MvPowerSeries D.Φ ℂ_[p]),map_zero] at lim
    exact lim
  let cost := ‖(p : ℂ_[p])‖
  have pos (N : ℕ) : 0 < cost ^ N := pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)) N
  have jet (N m : ℕ) : ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (cost ^ N) m 0 (iter (act a) (p ^ n) i) := by
    have small (i) (e : D.Φ →₀ ℕ) : ∀ᶠ n : ℕ in atTop, ‖coeff e (iter (act a) (p ^ n) i)‖ < cost ^ N := by
      have h := ((tendsto_pi_nhds.mp (iterlim i)) e).eventually (Metric.ball_mem_nhds _ (pos N))
      change ∀ᶠ n in atTop, dist (coeff e (iter (act a) (p ^ n) i)) (coeff e (0 : MvPowerSeries D.Φ ℂ_[p])) < cost ^ N at h
      simpa only [map_zero,dist_eq_norm,sub_zero] using h
    obtain ⟨n₀,bound⟩ := (Filter.eventually_all.mpr fun i ↦
      (Tate.PartialEvaluation.degLE (σ := D.Φ) m).eventually_all.mpr fun e _ ↦ small i e).exists_forall_of_atTop
    exact ⟨n₀,fun n hn i e he ↦ by simpa only [map_zero,zero_sub,norm_neg] using
      (bound n hn i e (Tate.PartialEvaluation.mem_degLE.mpr he.le)).le⟩
  obtain ⟨W,_,unit,adj⟩ := J.orderChart_poincareAdjoint p Y hY a
  refine ⟨{ Sp := act p, hSp0 := center _, hXp := ?_
            Sb := act a, Sb' := act (star a), hSb0 := center _, hSb'0 := center _
            hSb_int := fun i ↦ Tate.CpCharacterValuation.norm_coeff_map_le_one _
            c_lim := cost, hc0 := norm_nonneg _, hc1 := New.norm_p_lt_one, q_lim := p
            hlim_Sb := jet, u₀ := u, hu₀ := norm_ringOfIntegers_le (ιₚ.comp (Φ j)) (star a)
            hSb'_eig := ?_, ζ := 1, hζ := norm_one, hu_lim := ?_
            hAdjUnit := fun Q U h ↦ ⟨W,unit,adj _ Q U h⟩, hXt := scaled }⟩
  · intro i
    have weights : (fun l : D.Φ ↦ ιₚ (Φ l ((p : 𝓞 D.E) : D.E))) = fun _ : D.Φ ↦ (p : ℂ_[p]) := by
      funext l
      simp
    rw [← weights]
    exact dil _ i
  · have identity := Tate.MulSeriesJacobian.jac_of_subst_eq_rescale xe0 (center (star a)) (dil (star a))
    funext i
    have h := congrFun (congrFun identity i) j
    rw [Matrix.mul_diagonal] at h
    simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm u] using h
  · intro N
    obtain ⟨n₀,bound⟩ := (Metric.tendsto_atTop.mp huv) _ (pos N)
    exact ⟨n₀,fun n hn ↦ by rw [norm_sub_rev]; simpa only [dist_eq_norm] using (bound n hn).le⟩

/-- A mark whose conjugate prime occurs in the chosen type is the partner of
the nearest occupied row. All intervening positive steps, including the last,
are exits. -/
private theorem exists_exitInterval_of_conjugate_place
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d) (j l : D.Φ)
    (same : placeOfEmb (ιₚ.comp (Φ l)) = placeOfEmb (ιₚ.comp ((Φ j).comp (starRingEnd D.E)))) :
    ∃ (τ : D.Φ) (e : ℕ), 1 ≤ e ∧ (∀ m, 1 ≤ m → m ≤ e → m ∈ P.frobExitSet D.towerExp p τ) ∧
      P.partner D.towerExp p e τ = j := by
  let W := cmFieldWord D.E p
  let σ := W.c (Φ j)
  have cj : σ = (Φ j).comp (starRingEnd D.E) := by
    ext a
    exact (map_star_complex (Φ j) a).symm
  rw [← cj] at same
  have hq := hp.out.coprime_iff_not_dvd.mp hcop
  have disc := ERH.not_dvd_discr_of_not_dvd_q₁ P hq
  let w := placeOfEmb (ιₚ.comp (Φ l))
  let F := 𝓞 D.E ⧸ w.asIdeal
  let q := Ideal.Quotient.mk w.asIdeal
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem.mpr (natCast_mem_placeOfEmb _)])
  have size : Fintype.card F = p ^ (w.asIdeal.inertiaDeg ℤ) := by
    rw [← w.q_eq_pow_inertiaDeg (natCast_mem_placeOfEmb _), FinPlace.q,
      Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let g := Ideal.Quotient.lift w.asIdeal (reducedCMEmbedding p σ) fun t ht ↦ by
    have mem : t ∈ (placeOfEmb (ιₚ.comp σ)).asIdeal := by rw [← same]; exact ht
    simp [reducedCMEmbedding,Ideal.Quotient.eq_zero_iff_mem.mpr mem]
  obtain ⟨n,read⟩ := exists_frobenius_reading p (cmPrimeResidue p (Φ l)) g size
  have reachable : ∃ n : ℕ, ∃ τ : D.Φ, W.g^[n] (Φ τ) = σ := by
    refine ⟨n,l,ERH.eq_of_reducedCMEmbedding_eq P hq disc hd fun a ↦ ?_⟩
    rw [ERH.reducedCMEmbedding_cmFieldWord_g_iterate]
    exact (read (q a)).symm
  let e := Nat.find reachable
  obtain ⟨τ,atEnd⟩ := Nat.find_spec reachable
  have unmarked : ¬W.mark σ := fun marked ↦ (W.cm (Φ j)).mp marked ((cmFieldWord_markEquiv D.E p).symm j).2
  have pos : 1 ≤ e := by
    by_contra! h
    have eq : e = 0 := by omega
    change W.g^[e] (Φ τ) = σ at atEnd
    rw [eq,Function.iterate_zero_apply] at atEnd
    exact unmarked (atEnd ▸ ((cmFieldWord_markEquiv D.E p).symm τ).2)
  have gap (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ e) : m ∈ P.frobExitSet D.towerExp p τ := by
    by_contra missing
    have marked := (cmFieldWord_mark_iterate_iff hq disc hd τ m).2 missing
    apply Nat.find_min reachable (show e-m < e by omega)
    refine ⟨InfinitePlace.mk (W.g^[m] (Φ τ)),?_⟩
    rw [show Φ (InfinitePlace.mk (W.g^[m] (Φ τ))) = W.g^[m] (Φ τ) from marked.symm,
      ← Function.iterate_add_apply,Nat.sub_add_cancel hi]
    exact atEnd
  refine ⟨τ,e,pos,gap,?_⟩
  have exit := gap e pos le_rfl
  rw [← ERH.cmFieldWord_partner_eq_partner_of_mem_frobExitSet P hd τ exit]
  have ex : e ∈ W.exitTimes ((cmFieldWord_markEquiv D.E p).symm τ) := by
    rwa [ERH.cmFieldWord_exitTimes_eq_frobExitSet P hq disc hd τ]
  have partner := W.partner_val_of_mem_exitTimes ex
  change _ = W.c (W.g^[e] (Φ τ)) at partner
  rw [atEnd,W.hc] at partner
  exact (congrArg InfinitePlace.mk partner).trans (PlaceEmbedding.mk_Φ j)

/-- Every direction of the joint model supplies the receiver's free-row or
étale-cycle input on the same scaled coordinates. -/
theorem JointStageRealization.tateRowData
    (J : ERH.JointStageRealization P D.towerExp) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (frame : HasCubicalFrameAt (D := D) J.model p)
    (hint : ∀ i j, ‖jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) i j‖ ≤ 1)
    (hdet : ‖(jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))).det‖ = 1)
    (scaled : ∀ i e, ‖coeff e (rescale (actualVarpi D p hcop hd)
      ((J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)))‖ ≤ 1) (j : D.Φ) :
    Nonempty (UnramifiedTateFreeRowsData J.model p hcop hd j) ∨
      Nonempty (UnramifiedTateEtaleCycleData J.model p hcop hd j) := by
  by_cases existsPlace : ∃ l : D.Φ, placeOfEmb (ιₚ.comp (Φ l)) = placeOfEmb (ιₚ.comp ((Φ j).comp (starRingEnd D.E)))
  · obtain ⟨l,same⟩ := existsPlace
    obtain ⟨τ,e,pos,gap,rfl⟩ := exists_exitInterval_of_conjugate_place hcop hd j l same
    obtain ⟨E,_,_⟩ := JointStageRealization.exists_tateIntegralData_at_partner J hcop hd frame hint hdet scaled τ pos gap
    exact Or.inl ⟨{ E with η := E.y 1, hη := E.hy 1, hSb'_eig := by simpa only [← E.hcol] using E.hSb'_eig }⟩
  · exact Or.inr (JointStageRealization.nonempty_tateEtaleCycleData J hcop hd scaled j (fun l eq ↦ existsPlace ⟨l,eq⟩))

/-- The large-prime H1 constructor on the joint model. At a good odd
reading the two Tate row constructions supply its entire first-exit branch.
The remaining character is the no-first-exit input on those same coordinates. -/
theorem JointStageRealization.directLargePrimeData_of_noFirstExitCharacter
    (J : ERH.JointStageRealization P D.towerExp)
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (good : p.Coprime J.exists_modelJacobian_clearer.choose ∨
      (∀ i j, ‖jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) i j‖ ≤ 1) ∧
      ‖(jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))).det‖ = 1)
    (l : D.Φ → ℕ) (character : p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∉ P.frobExitSet D.towerExp p τ) →
      ∃ (G : MvPowerSeries D.Φ (valRingCp p)) (a : D.Φ → ℂ_[p]),
        (∀ τ, ‖a τ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          (cmFieldWord D.E p).radius p ((cmFieldWord_markEquiv D.E p).symm τ)))) ∧
        ∀ e : D.Φ →₀ ℕ, coeff e (integralCoordPullback J.model G) =
          (∏ τ, a τ ^ e τ) / ((∏ τ, (e τ).factorial : ℕ) : ℂ_[p])) :
    DirectLargePrimeData D J.model l p := by
  obtain ⟨hint,hdet⟩ := good.elim (J.exists_modelJacobian_clearer.choose_spec.2 p) id
  obtain ⟨frame,scaled⟩ := frame_and_scaled_modelX J hp3 hcop hd hint hdet
  have hU := JointStageRealization.norm_constantCoeff_U_eq_one J p
  apply DirectLargePrimeData.of_cubicalFrame_tate hcop hd hU hint hdet (fun _ ↦ frame) character
  intro _ exits
  exact ⟨fun τ hτ ↦ JointStageRealization.nonempty_tateFirstExitData J hcop hd frame hint hdet
    scaled τ (exits τ hτ), h_other_int_of_rowData J.model hcop hd hU frame hint hdet
      (fun j _ ↦ JointStageRealization.tateRowData J hcop hd frame hint hdet scaled j)⟩


open Tate Tate.AdjointComparison Tate.ExponentialLimit Tate.DiagonalisingChart
  Tate.MulSeriesJacobian Tate.PartialEvaluation Tate.LogDerivativeUnitOfCube

/-- On the actual logarithmic derivative every unit monomial is a pure power
from the occupied predecessor chain, and each such monomial is a unit. -/
theorem UnramifiedTateIntegralData.scaledLogDeriv_unitChain
    {TM : ERH.ThetaModel P D.towerExp} {hcop : p.Coprime (P.q₁ D.towerExp)} {hd : p ≠ P.d} {j : D.Φ}
    (E : UnramifiedTateIntegralData TM p hcop hd j)
    (hU : ‖(ιₚ (TM.K.val (constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (hint : ∀ i j, ‖jac (fun i ↦ (TM.X i).map (ιₚ.comp TM.K.val.toRingHom)) i j‖ ≤ 1)
    (hdet : ‖(jac (fun i ↦ (TM.X i).map (ιₚ.comp TM.K.val.toRingHom))).det‖ = 1) :
    let row (n : ℕ) := (prevPerm : Equiv.Perm (Occ E.h E.dbar))^[n] E.s₀
    let α (n : ℕ) := Finsupp.single (E.emb (top (row n))) (p ^ (E.dd + ∑ i ∈ Finset.range n, gap (row i)))
    let S := scaledLogDeriv TM hU (actualVarpi D p hcop hd) (actualKappa p) j
    (∀ n, ‖coeff (α n) S‖ = 1) ∧ ∀ b, ‖coeff b S‖ = 1 → ∃ n, b = α n := by
  let Xc := fun i ↦ (TM.X i).map (ιₚ.comp TM.K.val.toRingHom)
  let U := TM.U.map (ιₚ.comp TM.K.val.toRingHom)
  let θ := C (constantCoeff U)⁻¹ * U
  have hpK : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := New.norm_p_eq_inv
  have hπ : ‖(p : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / ((1 : ℕ) : ℝ))) := by
    rw [hpK,Nat.cast_one,div_one,Real.rpow_neg_one]
  have detUnit : IsUnit (jac Xc).det := isUnit_iff_ne_zero.2 fun z ↦ by
    rw [show (jac (fun i ↦ (TM.X i).map (ιₚ.comp TM.K.val.toRingHom))).det = 0 from z,norm_zero] at hdet
    exact zero_ne_one hdet
  have lin := coeff_single_of_subst_eq_rescale H.x_zero E.hSp0 E.hXp detUnit
  have subst := subst_limit_iter_eq_rescale H.x_zero E.hc0 E.hc1 E.q_lim E.hSb0 E.hw₀ E.hXSb E.hlim_Sb E.hw_lim
  have adjoint (Q V : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) (hQ : IsPoincare p θ Xc E.Sp Q V) (a) :
      ‖coeff a ((PoincareDefect.hy Q fun z ↦ E.Vx z E.k).subst E.Sεy -
        C (E.ζy ^ p ^ ((E.s₀.1.val + E.dd) % E.h)) * PoincareDefect.hy Q fun z ↦ E.Vx z E.k)‖ ≤ 1 := by
    obtain ⟨W,hW,identity⟩ := E.hAdjUnit Q V hQ
    have symmQ : swap Q = Q := by rw [swap_eq_rename,hQ.2.1]
    exact norm_coeff_hy_subst_limit_sub_le symmQ hQ.2.2.1 E.hSb0 E.hSb'0 identity E.hSb'_eig hW E.hVk
      E.hSb_int E.hu₀ E.hc0 E.hc1 E.q_lim E.hSεy E.hSεy0 E.hlim_Sb E.hu_lim a
  obtain ⟨r,F,G,hF,hF0,hG,hG0,hFG,hGF,hJ,hE,shift,row,row0,hinr,htop,hzero⟩ :=
    exists_diagonalising_chart_of_eigenbasis E.hh one_pos hpK hπ E.hSεy E.hSεy0 E.hSπy E.hSπy0 E.hεqy E.hπεy
      E.hζy E.hgeny1 E.hgeny0 E.hhomy E.hVWy E.hWVy E.hεVy E.hπVy E.hcardy E.hθy E.hK1y E.hK2y
      (E.hy 1) E.hyπ E.hyε E.hys
  have single (i : ℕ) (hi : i < E.h) : E.dbar i ≤ 1 := by have := E.hdual i hi; omega
  obtain ⟨m,hm,hlin⟩ := exists_linearPart_single_unit_of_diagonalising_unramified E.hh single
    H.x_zero E.hSεy0 hint hdet E.hζy hF hF0 hG hG0 hGF hJ hE E.hev1 E.hev0 subst
  obtain ⟨powRad,ltOne,sumRad⟩ := carryWeight_unramified_firstExit_identities (p := p)
    E.hh E.hdual E.s₀ E.hdd E.hfree
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have oneLt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let L := lam E.t (p : ℂ_[p]) (top E.s₀)
  have normL : ‖L‖ = (p : ℝ) ^ (-(CarryWeight.radius p E.h (rowCost E.dbar 1) E.s₀.1.val : ℝ)) := by
    simp only [L,lam,top,pow_zero,mul_one]
    exact E.ht _ E.s₀.1.isLt E.s₀.2
  have nz : ‖L‖ ≠ 0 := normL.trans_ne (Real.rpow_pos_of_pos pos _).ne'
  let c := L⁻¹ ^ (p ^ E.dd)
  have scale : ‖c‖ * ‖L‖ ^ (p ^ E.dd) = 1 := by
    rw [show ‖c‖ = (‖L‖ ^ (p ^ E.dd))⁻¹ by simp [c],inv_mul_cancel₀ (pow_ne_zero _ nz)]
  have normC : ‖c‖ = (p : ℝ) ^ (CarryWeight.radius p E.h (rowCost E.dbar 1)
      ((E.s₀.1.val + E.dd) % E.h) : ℝ) := by
    simp only [c,norm_pow,norm_inv,normL,← Real.rpow_neg pos.le,neg_neg,← Real.rpow_natCast,
      ← Real.rpow_mul pos.le]
    rw [mul_comm,Nat.cast_pow,powRad]
  have normCp : ‖c * (p : ℂ_[p])‖ = (p : ℝ) ^ ((CarryWeight.radius p E.h (rowCost E.dbar 1)
      ((E.s₀.1.val + E.dd) % E.h) : ℝ) - 1) := by
    rw [norm_mul,normC,hpK,← Real.rpow_neg_one,← Real.rpow_add pos,sub_eq_add_neg]
  have small : ‖c * (p : ℂ_[p])‖ < 1 := normCp.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg oneLt (by linarith))
  have actual : ‖(actualKappa p)⁻¹ * actualVarpi D p hcop hd j‖ = ‖c * (p : ℂ_[p])‖ := by
    rw [normCp,norm_mul,norm_inv,norm_actualKappa p,norm_actualVarpi D p hcop hd,
      ← Real.rpow_neg pos.le,← Real.rpow_add pos,E.hrad_eq]
    congr 1
    linarith
  obtain ⟨ϖ,hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) (Nat.sub_pos_of_lt hp.out.one_lt)
  exact Tate.LogDerivativeChain.isPurePower_logDerivative_of_cubicalFrame E.hh one_pos hpK hϖ hπ
    (fun _ ↦ Iff.rfl) H E.hSp E.hSp0 lin E.hSεx E.hSεx0 E.hSπx E.hSπx0 E.hεqx E.hπεx E.hpεx E.hpπx
    E.hζx E.hgenx1 E.hgenx0 E.hhomx E.hVWx E.hWVx E.hεVx E.hπVx E.hcardx E.hθx E.hK1x E.hK2x
    E.hξx E.hξxπ E.hξxε E.hxs E.hξxp E.k E.s E.hk E.hVk E.hgk E.hy E.hy0 E.hyS E.hN
    E.hSεy0 E.hSπy E.hSπy0 E.hπεy E.hpεy E.hpπy E.hζy hF hF0 hG hG0 hFG hGF hJ hE shift row row0
    E.hyπ hinr htop hzero E.ht E.hdd E.hfree scale small adjoint E.hdual E.hrow E.hXp E.hemb
    E.hev1 E.hev0 subst hm hlin E.htlam E.hXt actual (canonicalLogDeriv_mul_normalized TM hU) j E.hcol

/-- The actual chart supplies the masked leading monomial at every near pair.
Only the character and its divided powers remain in the small-prime constructor. -/
theorem JointStageRealization.directSmallPrimeData_of_character
    (J : ERH.JointStageRealization P D.towerExp) (hcop : p.Coprime (P.q₁ D.towerExp))
    (hd : p ≠ P.d) (hk : p ≤ D.k)
    (hint : ∀ i j, ‖jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) i j‖ ≤ 1)
    (hdet : ‖(jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))).det‖ = 1)
    (l : D.Φ → ℕ) (G : MvPowerSeries D.Φ (valRingCp p)) (a : D.Φ → ℂ_[p])
    (rates : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
      (cmFieldWord D.E p).radius p ((cmFieldWord_markEquiv D.E p).symm τ))))
    (divided : ∀ l₂ : D.Φ →₀ ℕ, coeff l₂ (integralCoordPullback J.model G) =
      (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p])) :
    DirectSmallPrimeData D J.model l p := by
  have hU := JointStageRealization.norm_constantCoeff_U_eq_one J p
  have hp3 := three_le_of_not_dvd_q₁ P (hp.out.coprime_iff_not_dvd.mp hcop)
  obtain ⟨H,scaled⟩ := frame_and_scaled_modelX J hp3 hcop hd hint hdet
  let S := scaledLogDeriv J.model hU (actualVarpi D p hcop hd) (actualKappa p)
  have integral (j : D.Φ) : ∀ b, ‖coeff b (S j)‖ ≤ 1 := by
    rcases JointStageRealization.tateRowData J hcop hd H hint hdet scaled j with ⟨⟨E⟩⟩ | ⟨⟨E⟩⟩
    · exact norm_coeff_scaledLogDeriv_le_one_of_unramified_freeRows J.model hcop hd hU H hint hdet j E
    · exact norm_coeff_scaledLogDeriv_le_one_of_etaleCycle J.model hcop hd hU H hint j E
  apply DirectSmallPrimeData.of_cubicalFrame hcop hd hU H G rates divided
    (canonicalLogDeriv_mul J.model hU) (N := fun j ↦ toValRingCpSeries (S j) (integral j))
    (fun j ↦ map_toValRingCpSeries (S j) (integral j))
  dsimp only
  intro τ mem
  have ex := (New.Data.isNearPair_nearPairExponent (Finset.mem_filter.mp mem).2).exponent_mem
  obtain ⟨E,chain,⟨n,mark,deg⟩⟩ := JointStageRealization.exists_tateIntegralData_at_exit J hcop hd H hint hdet scaled τ ex
  obtain ⟨unit,only⟩ := E.scaledLogDeriv_unitChain hU H hint hdet
  exact isLeastDegUnitModMax_maskDiag_of_chain hcop hk mem (integral _) _ _ unit only chain n mark deg

end ERH.GeometricSuppliers
