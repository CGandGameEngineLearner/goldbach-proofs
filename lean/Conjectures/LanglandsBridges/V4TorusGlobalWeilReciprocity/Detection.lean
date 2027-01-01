import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Level
import Mathlib.GroupTheory.FiniteAbelian.Basic

namespace LB4
noncomputable section
variable {F : Type} [Field F] {n : ℕ} {A : Type} [CommGroup A]

def FiniteReciprocity : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (a : Action F n) (W : Prolong F) (U : Set (Place F))
    (γ : ∀ v, D (W v)) (t : ∀ v, K (W v)) (ht : ∀ v, Uniform (W v) (t v))
    (A : Type) [CommGroup A] [Finite A] (c : Aut F → Y n → A),
    (∀ g : Aut F, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, Above v (W v)) → (∀ v, Frob v (W v) (γ v)) →
    (∀ g ∈ Weil p F, ∀ μ ν, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite → (∀ v ∈ U, ∀ s ∈ (W v).inertiaSubgroup F,
      a s.val = 1 ∧ ∀ μ, c s.val μ = 1) →
    (∃ J : IntermediateField F (AlgebraicClosure F), FiniteDimensional F J ∧ Normal F J ∧
      ∀ g ∈ Geometric p F, g ∈ J.fixingSubgroup → ∀ μ, c g μ = 1) →
    ∃ r : ℕ, ∀ x : Adeles L a W, Rational L a W x.val →
      ∀ d : Place F → Y n, AtLevel a W U t ht r x.val d →
        (∏ᶠ v, c (γ v).val (d v)) = 1

theorem integer_separation (p : ℕ) [hp : Fact p.Prime] (x : Multiplicative ℤ)
    (h : ∀ m : ℕ, 0 < m → ∃ j : ℕ, ((x ^ (p^j)).toAdd : ZMod m) = 0) :
    x = 1 := by
  let z := x.toAdd
  let m := 1 + p * z.natAbs
  have hpos : 0 < m := Nat.add_pos_left one_pos _
  obtain ⟨j,hj⟩ := h m hpos
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,toAdd_pow,nsmul_eq_mul] at hj
  have hdiv : m ∣ p ^ j * z.natAbs := by
    have h' := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hj)
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h'
  have hcop : m.Coprime p := (Nat.coprime_add_mul_left_left 1 p _).mpr (Nat.coprime_one_left _)
  have hm : m ∣ z.natAbs := (hcop.pow_right j).dvd_of_dvd_mul_left hdiv
  have he : z = 0 := by
    by_contra hne
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hm
    have hl : z.natAbs ≤ p * z.natAbs := Nat.le_mul_of_pos_left _ hp.out.pos
    exact (Nat.not_succ_le_self (p*z.natAbs)) (by simpa only [m,Nat.add_comm,Nat.succ_eq_add_one] using hle.trans hl)
  exact Multiplicative.toAdd.injective he

/-- A single finite quotient detects torsion. All further finite tests may
allow a different nonnegative p-power for each quotient. -/
theorem finite_detection (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Group.FG G] :
    ∃ (B : Type) (_ : CommGroup B) (_ : Finite B) (f : G →* B),
      ∀ x : G, f x = 1 →
      (∀ (C : Type) [CommGroup C] [Finite C] (φ : G →* C), ∃ j : ℕ, φ (x^(p^j)) = 1) →
      x = 1 := by
  obtain ⟨ι,J,_,_,q,hq,e,⟨u⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let B := (i : ι) → Multiplicative (ZMod (q i ^ e i))
  let _ (i : ι) : NeZero (q i ^ e i) := ⟨pow_ne_zero _ (hq i).ne_zero⟩
  let f : G →* B := (MonoidHom.snd _ B).comp u.toMonoidHom
  refine ⟨B,inferInstance,inferInstance,f,fun x hx h => u.injective ?_⟩
  rw [map_one]
  refine Prod.ext ?_ hx
  funext i
  apply integer_separation p ((u x).1 i)
  intro m hm
  let : NeZero m := ⟨hm.ne'⟩
  let ev : G →* Multiplicative ℤ :=
    { toFun := fun y => (u y).1 i
      map_one' := by rw [map_one];rfl
      map_mul' := fun a b => by rw [map_mul];rfl }
  let red : Multiplicative ℤ →* Multiplicative (ZMod m) :=
    AddMonoidHom.toMultiplicative (Int.castRingHom (ZMod m)).toAddMonoidHom
  obtain ⟨j,hj⟩ := h _ (red.comp ev)
  refine ⟨j,?_⟩
  rw [MonoidHom.comp_apply,map_pow ev] at hj
  exact congrArg Multiplicative.toAdd hj

theorem support_general (α : Place F → Y n → A)
    (hα : ∀ v μ ν, α v (μ+ν) = α v μ * α v ν)
    (d : Place F → Y n) (hd : (Function.support d).Finite) :
    (Function.mulSupport (fun v => α v (d v))).Finite := by
  apply hd.subset
  intro v h hv
  apply h
  change d v = 0 at hv
  change α v (d v) = 1
  have h0 := hα v 0 0
  rw [zero_add] at h0
  rw [hv]
  exact mul_left_cancel (show α v 0 * α v 0 = α v 0 * 1 by rw [← h0,mul_one])

theorem raise_general (α : Place F → Y n → A)
    (hα : ∀ v μ ν, α v (μ+ν) = α v μ * α v ν)
    (d : Place F → Y n) (hd : (Function.support d).Finite) (r : ℕ) :
    (∏ᶠ v, α v (d v)) ^ r = ∏ᶠ v, α v ((r • d) v) := by
  rw [finprod_pow (support_general α hα d hd)]
  apply finprod_congr
  intro v
  simp only [Pi.smul_apply]
  induction r with
  | zero =>
    rw [pow_zero,zero_smul]
    have h0 := hα v 0 0
    rw [zero_add] at h0
    exact mul_left_cancel (show α v 0 * 1 = α v 0 * α v 0 by rw [← h0,mul_one])
  | succ r ih => rw [pow_succ,succ_nsmul,hα,ih]

variable (L : IntermediateField F (AlgebraicClosure F)) (a : Action F n)
    (W : Prolong F) (U : Set (Place F)) (t : ∀ v, K (W v))
    (ht : ∀ v, Uniform (W v) (t v))

theorem weaker_level (x : X W n) (d : Place F → Y n) {i j : ℕ} (hij : i ≤ j)
    (hd : AtLevel a W U t ht j x d) : AtLevel a W U t ht i x d := by
  refine ⟨hd.1,hd.2.1,hd.2.2.1,fun v hv => ⟨(hd.2.2.2 v hv).1,fun m => ?_⟩⟩
  have hlt : Valued.v ((x v m).val - 1) < Valued.v (t v) ^ j := (hd.2.2.2 v hv).2 m
  exact hlt.trans_le (pow_le_pow_of_le_one zero_le (ht v).small.le hij)

theorem detect_principal (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (G : Type) [CommGroup G] [Group.FG G]
    (α : Place F → Y n → G) (hα : ∀ v μ ν, α v (μ+ν) = α v μ * α v ν)
    (law : ∀ (C : Type) [CommGroup C] [Finite C] (φ : G →* C), ∃ r : ℕ,
      ∀ x : Adeles L a W, Rational L a W x.val →
      ∀ d : Place F → Y n, AtLevel a W U t ht r x.val d →
        (∏ᶠ v, φ (α v (d v))) = 1) :
    ∃ r : ℕ, ∀ x : Adeles L a W, Rational L a W x.val →
      ∀ d : Place F → Y n, AtLevel a W U t ht r x.val d →
        (∏ᶠ v, α v (d v)) = 1 := by
  obtain ⟨B,_,_,f,hf⟩ := finite_detection p G
  obtain ⟨r,hr⟩ := law B f
  refine ⟨r+1,fun x hx d hd => hf _ ?_ ?_⟩
  · rw [f.map_finprod (support_general α hα d hd.1)]
    exact hr _ hx d (weaker_level a W U t ht _ _ (Nat.le_succ _) hd)
  · intro C _ _ φ
    obtain ⟨j,hj⟩ := law C φ
    have hfit := raise_level L a W U t ht p x d r j hd
    have hfit' := weaker_level a W U t ht _ _ (Nat.lt_pow_self hp.out.one_lt).le hfit
    refine ⟨j,?_⟩
    rw [raise_general α hα d hd.1,φ.map_finprod (support_general α hα _ hfit'.1)]
    exact hj _ ((Diagonal L a W).pow_mem hx (p^j)) _ hfit'

end
end LB4
