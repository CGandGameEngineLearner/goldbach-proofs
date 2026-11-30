import New.Derivatives.Vacuum.MarkedConjugateExponential

/-! # Fractional ideal of the period lattice of a conjugate CM exponential -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov New.Space
open scoped Classical nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel

/-- For a diagonal CM action in the full rational degree, the orbit of any
nonzero period spans the rational lattice. In particular the entire integral
period lattice is a diagonal multiple of a single fractional ideal. -/
theorem exists_fractionalIdeal_of_stable_periods {E I : Type} [Field E] [NumberField E]
    [Fintype I] [Nonempty I] (χ : I → E →+* ℂ)
    (Λ : Submodule ℤ (I → ℂ)) [IsFullRankLattice Λ]
    (dim : Module.finrank ℚ E = Module.finrank ℝ (I → ℂ))
    (stable : ∀ (a : 𝓞 E) v, v ∈ Λ → (fun j ↦ χ j a * v j) ∈ Λ) :
    ∃ (v : I → ℂ) (J : FractionalIdeal (𝓞 E)⁰ E), (∀ i, v i ≠ 0) ∧ 1 ∈ J ∧
      ∀ z, z ∈ Λ ↔ ∃ a ∈ J, z = fun j ↦ χ j a * v j := by
  classical
  have hit (i : I) : ∃ v ∈ Λ, v i ≠ 0 := by
    by_contra! H
    let π : (I → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj i
    have incl : Submodule.span ℝ (Λ : Set (I → ℂ)) ≤ LinearMap.ker π :=
      Submodule.span_le.mpr (fun z hz ↦ H z hz)
    rw [IsZLattice.span_top (K := ℝ)] at incl
    have e := incl (show (Pi.single i 1 : I → ℂ) ∈ (⊤ : Submodule ℝ _) from trivial)
    have : (Pi.single i 1 : I → ℂ) i = 0 := e
    simp at this
  let i₀ := Classical.arbitrary I
  obtain ⟨v,hv,hi⟩ := hit i₀
  let f : E →+ (I → ℂ) :=
    { toFun := fun a j ↦ χ j a * v j
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp [add_mul] }
  have inj : Function.Injective f := by
    intro a b hab
    exact (χ i₀).injective (mul_right_cancel₀ hi (congrFun hab i₀))
  let f₀ : 𝓞 E →ₗ[ℤ] Λ :=
    ((f.comp (algebraMap (𝓞 E) E).toAddMonoidHom).toIntLinearMap).codRestrict Λ
      (fun a ↦ stable a v hv)
  have inj₀ : Function.Injective f₀ := fun _ _ h ↦ Subtype.ext (inj (congrArg Subtype.val h))
  let L := LinearMap.range f₀
  have rank : Module.finrank ℤ L = Module.finrank ℤ Λ :=
    (LinearEquiv.ofInjective f₀ inj₀).finrank_eq.symm.trans
      ((RingOfIntegers.rank E).trans (dim.trans (ZLattice.rank ℝ Λ).symm))
  let : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have finite : Finite (Λ ⧸ L) := L.finiteQuotientOfFreeOfRankEq rank
  let n := L.toAddSubgroup.index
  have hn : n ≠ 0 := L.toAddSubgroup.index_ne_zero_iff_finite.mpr finite
  have multiple (x : I → ℂ) (hx : x ∈ Λ) : ∃ r : 𝓞 E, f r = n • x := by
    obtain ⟨r,hr⟩ := L.toAddSubgroup.nsmul_index_mem (⟨x,hx⟩ : Λ)
    exact ⟨r,congrArg Subtype.val hr⟩
  let J₀ : Submodule (𝓞 E) E :=
    { carrier := {a | f a ∈ Λ}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by simpa only [Set.mem_ofPred_eq,map_add] using Λ.add_mem ha hb
      smul_mem' := by
        intro a b hb
        have h := stable a (f b) hb
        change (fun j ↦ χ j (a • b) * v j) ∈ Λ
        simpa only [Algebra.smul_def, map_mul, mul_assoc, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h }
  have frac : IsFractional (𝓞 E)⁰ J₀ := by
    refine ⟨(n : 𝓞 E), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn), ?_⟩
    intro a ha
    obtain ⟨r,hr⟩ := multiple (f a) ha
    refine ⟨r,inj ?_⟩
    simpa only [Nat.cast_smul_eq_nsmul,map_nsmul] using hr
  let J : FractionalIdeal (𝓞 E)⁰ E := ⟨J₀,frac⟩
  have repr (x : I → ℂ) (hx : x ∈ Λ) : ∃ a ∈ J, x = f a := by
    obtain ⟨r,hr⟩ := multiple x hx
    have he : f ((r : E) / n) = x := by
      ext j
      have h : χ j r * v j = (n : ℂ) * x j := by simpa [f] using congrFun hr j
      change χ j ((r : E) / n) * v j = x j
      rw [map_div₀,map_natCast,div_mul_eq_mul_div,div_eq_iff (Nat.cast_ne_zero.mpr hn),mul_comm (x j)]
      exact h
    exact ⟨_,show f ((r : E) / n) ∈ Λ from he ▸ hx, he.symm⟩
  refine ⟨v,J,?_,?_,fun z ↦ ⟨repr z,?_⟩⟩
  · intro j hj
    obtain ⟨x,hx,hj'⟩ := hit j
    obtain ⟨a,_,rfl⟩ := repr x hx
    exact hj' (by simp [f,hj])
  · change f 1 ∈ Λ
    simpa [f] using hv
  · rintro ⟨a,ha,rfl⟩
    exact ha


/-- The projected marked exponential has precisely the uniformizing period lattice as kernel. -/
theorem markedExpMap_kernel {K : Type} [Field K] {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {V : Type} [FinComplexSpace V] (η : K →+* ℂ)
    (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) V) (x : V) :
    markedExpMap (M := M) u x = 0 ↔ x ∈ u.lattice :=
  (markedExpMapOfBaseChange_spec (M := M)
    (Variety.isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η)) u).2.1 x

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}

local notation "I" => P.Φ s
local notation "Eₛ" => P.E s

/-- On every conjugate of the very same integral stage, the normalized
exponential has CM characters obtained by applying the embedding to the
native algebraic characters. Its kernel is one fractional ideal, read on
the corresponding marked axes. No target period lattice is supplied. -/
theorem MarkedPrincipalCMStage.exists_conjugatePeriodIdeal
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : I → ℂ, S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (η : TM.K →+* ℂ) :
    let σ := liftToEmbedding TM.K.val.toRingHom η
    let M := S.principal.model S.parallelogram
    letI : ModuleObj (𝓞 Eₛ) M.group := S.action
    ∃ (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) (I → ℂ))
      (b : I → ℂ) (J : FractionalIdeal (𝓞 Eₛ)⁰ Eₛ),
      (∀ x, chartDeriv w η (markedExpMap (M := M) u) x = x) ∧
      (∀ (a : 𝓞 Eₛ) x, markedExpMap (M := M) u (fun j ↦ σ (Φ j (a : Eₛ)) * x j) = a • markedExpMap u x) ∧
      (∀ i, b i ≠ 0) ∧ 1 ∈ J ∧ ∀ x, x ∈ u.lattice ↔ ∃ a ∈ J, x = fun j ↦ σ (Φ j a) * b j := by
  let σ := liftToEmbedding TM.K.val.toRingHom η
  let M := S.principal.model S.parallelogram
  let : ModuleObj (𝓞 Eₛ) M.group := S.action
  have hS : S.geometricChart.IsCMMarked := S.cm_marked
  obtain ⟨u₀⟩ := powers.exists_conjugateUniformisation S.parallelogram η
  obtain ⟨u,hu,act⟩ := exists_chartNormalizedExponential (M := M) hw η u₀
  have kernel (x : I → ℂ) : markedExpMap (M := M) u x = 0 ↔ x ∈ u.lattice := by
    exact markedExpMap_kernel (M := M) η u x
  have column (a : 𝓞 Eₛ) (i j : I) : η (m a j i) = if j = i then σ (Φ i (a : Eₛ)) else 0 := by
    have h := congrArg σ (S.geometricChart.markedCMColumn hS TM.s_upper hw dual a i j)
    have coeff : σ (TM.K.val (m a j i)) = η (m a j i) :=
      RingHom.congr_fun (liftToEmbedding_comp TM.K.val.toRingHom η) _
    rw [← coeff,h]
    split <;> simp_all
  have cm (a : 𝓞 Eₛ) (x : I → ℂ) : markedExpMap (M := M) u (fun j ↦ σ (Φ j (a : Eₛ)) * x j) =
      a • markedExpMap u x := by
    convert act a x using 2
    funext j
    simp [Matrix.mulVec, Matrix.map_apply, dotProduct, column]
  let χ (i : I) : Eₛ →+* ℂ := σ.toRingHom.comp (Φ i)
  have dim : Module.finrank ℚ Eₛ = Module.finrank ℝ (I → ℂ) := by
    rw [finrank_real_of_complex, Module.finrank_fintype_fun_eq_card, finrank_eq_two_mul_card_infinitePlace]
  have closed (a : 𝓞 Eₛ) (v : I → ℂ) (hv : v ∈ u.lattice) :
      (fun j ↦ χ j a * v j) ∈ u.lattice := by
    exact (kernel _).1 ((cm a v).trans (by rw [(kernel v).2 hv, smul_zero]))
  obtain ⟨b,J,ne,one,lat⟩ := exists_fractionalIdeal_of_stable_periods χ u.lattice dim closed
  exact ⟨u,b,J,hu,cm,ne,one,lat⟩

end ERH.VacuumDescent.CubicalFibreModel
