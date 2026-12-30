import CommonSpectrum
import Conjectures.GeneralizedRamanujan.CentralUnipotentDirection

/- EDGE-Public IV C3. Contraction of a unipotent subgroup by integral weights.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/

section SourceScaling
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : Subgroup (End ℂ V)ˣ} {X : End ℂ V}

theorem representative (S : Submodule ℂ (End ℂ V))
    (hs : ∀ X ∈ S, (∀ Z ∈ S, LinearMap.trace ℂ V (X * Z) = 0) → X = 0)
    (l : Dual ℂ (End ℂ V)) :
    ∃ X ∈ S, ∀ Z ∈ S, l Z = LinearMap.trace ℂ V (X * Z) := by
  let f : S →ₗ[ℂ] Dual ℂ S := {
    toFun := fun x => pair S x.val
    map_add' := by
      intro x y
      ext z
      change LinearMap.trace ℂ V ((x.val + y.val) * z.val) = _
      rw [add_mul, map_add]
      rfl
    map_smul' := by
      intro c x
      ext z
      change LinearMap.trace ℂ V ((c • x.val) * z.val) = _
      rw [smul_mul_assoc, map_smul]
      rfl }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    have h : f x = 0 := hx
    exact show x = 0 from Subtype.ext (hs x.val x.property
      fun z hz => LinearMap.congr_fun h ⟨z,hz⟩)
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := S)).symm).mp hi
  obtain ⟨x,hx⟩ := sur (l.domRestrict S)
  exact ⟨x.val,x.property,fun z hz => (LinearMap.congr_fun hx ⟨z,hz⟩).symm⟩

theorem scaling (hc : UnitClosed J) (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥)
    (hx : X ∈ tangent J) (hn : IsNilpotent X) :
    ∃ Y ∈ tangent J, Y * X - X * Y = X := by
  let S := tangent J
  let ad := LinearMap.mulRight ℂ X - LinearMap.mulLeft ℂ X
  suffices X ∈ S.map ad from Submodule.mem_map.mp this
  by_contra he
  obtain ⟨l,hl,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  have hd := nondegenerate hc red
  obtain ⟨A,hA,h⟩ := representative S hd l
  have closed (Y : End ℂ V) (hy : Y ∈ S) : Y * X - X * Y ∈ S :=
    GRMirror.bracket (stable_tangent hc) ((linear_directions hc _).mp hy) _ hx
  have comm : Commute A X := by
    apply sub_eq_zero.mp
    apply hd _ (closed A hA)
    intro Z hz
    have h0 := Submodule.mem_map_of_mem (f := l) (Submodule.mem_map_of_mem (f := ad) hz)
    rw [hp,Submodule.mem_bot] at h0
    change l (Z*X-X*Z) = 0 at h0
    rw [h _ (closed Z hz),mul_sub,map_sub,← mul_assoc A Z,LinearMap.trace_mul_comm ℂ (A*Z) X] at h0
    rw [sub_mul,map_sub,mul_assoc,mul_assoc,sub_eq_zero]
    exact (sub_eq_zero.mp h0).symm
  apply hl
  rw [h _ hx,← isNilpotent_iff_eq_zero]
  exact LinearMap.isNilpotent_trace_of_isNilpotent (comm.isNilpotent_mul_left hn)


end GRHull
end

end SourceScaling

section SourceChange
open Module GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRChange
variable (φ : ℂ →+ ℂ)
def mirror (t : ℂ) := (assemble D entire.subtype entire.subtype_injective
    (fun a => Complex.exp (φ a * t))).choose

lemma mirror_on (t a : ℂ) (f : entire) (h : f ∈ W a) :
    mirror φ t f.val = Complex.exp (φ a * t) • f.val :=
  (assemble D entire.subtype entire.subtype_injective
    (fun c => Complex.exp (φ c * t))).choose_spec a f h

def ev (t : ℂ) : (ℂ → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj 0).comp (mirror φ t)

lemma ev_on (t a : ℂ) (f : entire) (h : f ∈ W a) :
    ev φ t f.val = Complex.exp (φ a * t) * f.val 0 := by
  change mirror φ t f.val 0 = _
  rw [mirror_on φ t a f h]
  rfl


lemma multiply (t : ℂ) {f g : ℂ → ℂ} (hf : f ∈ E) (hg : g ∈ E) :
    f*g ∈ E ∧ ev φ t (f*g) = ev φ t f * ev φ t g := by
  refine inductionE (P := fun f => f*g ∈ E ∧ ev φ t (f*g) = ev φ t f * ev φ t g) hf ?_ ?_
  · intro a u hu
    refine inductionE (P := fun g => u.val*g ∈ E ∧ ev φ t (u.val*g) = ev φ t u.val * ev φ t g) hg ?_ ?_
    · intro b v hv
      refine ⟨of_weight _ _ (weight_mul hu hv), ?_⟩
      change ev φ t (prod u v).val = _
      rw [ev_on φ _ _ _ (weight_mul hu hv), ev_on φ _ _ _ hu, ev_on φ _ _ _ hv,
        map_add, add_mul, Complex.exp_add]
      change _ * (u.val 0 * v.val 0) = _
      ring
    · intro r s hr hs
      rw [mul_add, map_add, map_add, hr.2, hs.2, mul_add]
      exact ⟨E.add_mem hr.1 hs.1,rfl⟩
  · intro r s hr hs
    rw [add_mul, map_add, map_add, hr.2, hs.2, add_mul]
    exact ⟨E.add_mem hr.1 hs.1,rfl⟩

lemma constants (c t : ℂ) : (fun _ : ℂ => c) ∈ E ∧ ev φ t (fun _ => c) = c := by
  let f : entire := ⟨fun _ => c, differentiable_const _⟩
  have hf : f ∈ W 0 := by
    rw [End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, zero_smul, sub_zero]
    apply Subtype.ext
    funext z
    exact deriv_const z c
  exact ⟨of_weight 0 f hf, by simpa [f] using ev_on φ t 0 f hf⟩

open MvPolynomial
theorem polynomial {ι : Type*} (x : ι → ℂ → ℂ) (hx : ∀ i, x i ∈ E) (t : ℂ)
    (p : MvPolynomial ι ℂ) :
    (fun z => eval (fun i => x i z) p) ∈ E ∧
    ev φ t (fun z => eval (fun i => x i z) p) = eval (fun i => ev φ t (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact constants φ c t
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨E.add_mem hp.1 hq.1, (map_add (ev φ t) _ _).trans (congrArg₂ (·+·) hp.2 hq.2)⟩
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    have h := multiply φ t hp.1 (hx i)
    rw [hp.2] at h
    exact h



variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {X : End ℂ V} {U : ℂ → End ℂ V}
def reflected (X : End ℂ V) (t : ℂ) := spectral X (fun a => Complex.exp (φ a * t))
def partner (X : End ℂ V) := spectral X (fun a => φ a)

theorem coefficients (h : Flow X U) (l : V →ₗ[ℂ] ℂ) (v : V) (t : ℂ) :
    (fun w => l (U w v)) ∈ E ∧ ev φ t (fun w => l (U w v)) = l (reflected φ X t v) := by
  refine Submodule.iSup_induction X.maxGenEigenspace
    (motive := fun v => (fun w => l (U w v)) ∈ E ∧
      ev φ t (fun w => l (U w v)) = l (reflected φ X t v)) (all_weights X v) ?_ ?_ ?_
  · intro a x hx
    obtain ⟨f,ef,hf⟩ := coeff_weight h l a x hx
    rw [← ef]
    refine ⟨of_weight a f hf, ?_⟩
    rw [ev_on φ t a f hf, ef]
    change _ * l (U 0 x) = _
    rw [h.1, reflected, spectral_on _ _ _ _ hx, map_smul]
    rfl
  · simp
    exact constants φ 0 t
  · intro x y hx hy
    simp only [map_add]
    exact ⟨E.add_mem hx.1 hy.1, (map_add (ev φ t) _ _).trans (congrArg₂ (·+·) hx.2 hy.2)⟩

theorem reflected_flow (X : End ℂ V) : Flow (partner φ X) (reflected φ X) := by
  constructor
  · ext v
    refine Submodule.iSup_induction X.maxGenEigenspace
      (motive := fun x => reflected φ X 0 x = x) (all_weights X v) ?_ (map_zero _) ?_
    · intro a x hx
      simp [reflected, spectral_on X _ a x hx]
    · intro x y hx hy
      rw [map_add, hx, hy]
  intro l v z
  refine Submodule.iSup_induction X.maxGenEigenspace
    (motive := fun x => HasDerivAt (fun w => l (reflected φ X w x))
      (l (reflected φ X z (partner φ X x))) z) (all_weights X v) ?_ ?_ ?_
  · intro a x hx
    simp only [reflected, partner, spectral_on X _ a x hx, map_smul, smul_eq_mul]
    convert (((hasDerivAt_id' z).const_mul (φ a)).cexp.mul_const (l x)) using 1
    ring
  · simpa using (hasDerivAt_const z (0 : ℂ))
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy


theorem entries (h : Flow X U) (l : End ℂ V →ₗ[ℂ] ℂ) (t : ℂ) :
    (fun w => l (U w)) ∈ E ∧ ev φ t (fun w => l (U w)) = l (reflected φ X t) := by
  let b := Module.finBasis ℂ V
  let L := fun i => l.comp (LinearMap.smulRightₗ (M := V) (b.coord i))
  have expand (A : End ℂ V) : l A = ∑ i, L i (A (b i)) := by
    have ha : A = ∑ i, (b.coord i).smulRight (A (b i)) := by
      ext x
      rw [LinearMap.sum_apply]
      simpa only [map_sum, map_smul, LinearMap.smulRight_apply, Basis.coord_apply]
        using (congrArg A (b.sum_repr x)).symm
    exact (congrArg l ha).trans (map_sum l _ _)
  have e : (fun w => l (U w)) = ∑ i, fun w => L i (U w (b i)) := by
    funext w
    rw [Finset.sum_apply, expand]
  rw [e, map_sum, expand]
  exact ⟨Submodule.sum_mem _ (fun i _ => (coefficients φ h (L i) (b i) t).1),
    Finset.sum_congr rfl fun i _ => (coefficients φ h (L i) (b i) t).2⟩

lemma reflect_add (X : End ℂ V) (z w : ℂ) :
    reflected φ X (z+w) = reflected φ X z * reflected φ X w := by
  ext v
  refine Submodule.iSup_induction X.maxGenEigenspace
    (motive := fun x => reflected φ X (z+w) x = reflected φ X z (reflected φ X w x))
    (all_weights X v) ?_ ?_ ?_
  · intro a x hx
    simp only [reflected, spectral_on X _ a x hx, map_smul, smul_smul, mul_add, Complex.exp_add]
    rw [mul_comm]
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

def unit (X : End ℂ V) (t : ℂ) : (End ℂ V)ˣ :=
  ⟨reflected φ X t, reflected φ X (-t), by rw [← reflect_add φ, add_neg_cancel, (reflected_flow φ X).1],
    by rw [← reflect_add φ, neg_add_cancel, (reflected_flow φ X).1]⟩

theorem reflect_neg (X : End ℂ V) (t : ℂ) : reflected φ (-X) t = reflected φ X (-t) := by
  ext v
  refine Submodule.iSup_induction X.maxGenEigenspace
    (motive := fun x => reflected φ (-X) t x = reflected φ X (-t) x) (all_weights X v) ?_ ?_ ?_
  · intro a x hx
    simp [reflected, spectral_on X _ a x hx, spectral_on (-X) _ (-a) x (flip hx)]
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]


variable {U : ℂ → (End ℂ V)ˣ}
theorem evaluate (h : UnitFlow X U) (t : ℂ) (q : TuplePolynomial (End ℂ V) 1) :
    ev φ t (fun z => tupleEval q (fun _ => U z)) = tupleEval q (fun _ => unit φ X t) := by
  let x := fun (b : Fin 1 × Bool × (End ℂ V →ₗ[ℂ] ℂ)) (z : ℂ) =>
    b.2.2 (if b.2.1 then (U z).val else ((U z)⁻¹).val)
  have he (b) : x b ∈ E ∧ ev φ t (x b) =
      b.2.2 (if b.2.1 then (unit φ X t).val else ((unit φ X t)⁻¹).val) := by
    obtain ⟨i, b, l⟩ := b
    cases b
    · have eq : ((unit φ X t)⁻¹).val = reflected φ X (-t) := rfl
      simpa only [x, Bool.false_eq_true, ite_false, h.inv, reflect_neg φ, eq] using
        entries φ (flow_neg h.flow) l t
    · exact entries φ h.flow l t
  exact (polynomial φ x (fun b => (he b).1) t q).2.trans
    (congrArg (fun y => MvPolynomial.eval y q) (funext fun b => (he b).2))


omit [FiniteDimensional ℂ V] in
theorem transfer {K : Subgroup (End ℂ V)ˣ} (hk : UnitClosed K)
    (hu : ∀ z, U z ∈ K) (g : (End ℂ V)ˣ) (L : (ℂ → ℂ) →ₗ[ℂ] ℂ)
    (he : ∀ q : TuplePolynomial (End ℂ V) 1,
      L (fun z => tupleEval q (fun _ => U z)) = tupleEval q (fun _ => g)) :
    g ∈ K := by
  refine hk g (fun q hq => ?_)
  have hz : (fun z => tupleEval q (fun _ => U z)) = (0 : ℂ → ℂ) :=
    funext (fun z => hq (U z) (hu z))
  exact Eq.trans (Eq.symm (he q)) (Eq.trans (congrArg L hz) (map_zero L))

theorem closed {K : Subgroup (End ℂ V)ˣ} (hk : UnitClosed K)
    (h : UnitFlow X U) (hu : ∀ z, U z ∈ K) (t : ℂ) : unit φ X t ∈ K :=
  transfer hk hu _ (ev φ t) (evaluate φ h t)

end GRChange
end

end SourceChange

section SourceWeights70
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {m : ℕ} {X Y : End ℂ V}

theorem spectral_basis (b : Frame m V) (Y : End ℂ V) :
    ∃ (c : Frame m V) (r : Fin m → ℂ), ∀ i, c i ∈ Y.maxGenEigenspace (r i) := by
  let S := fun a => (Y.maxGenEigenspace a : Set V)
  obtain ⟨s,hs,he,hl⟩ := exists_linearIndependent ℂ (⋃ a, S a)
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → V)) := by
    rw [Subtype.range_coe, he, Submodule.span_iUnion]
    simpa [S] using (ge_of_eq Y.iSup_maxGenEigenspace_eq_top)
  let d := Basis.mk hl ht
  let c := d.reindex (d.indexEquiv b)
  have hh (i) : ∃ a, c i ∈ Y.maxGenEigenspace a := by
    simp only [c,Basis.reindex_apply,d,Basis.coe_mk]
    exact Set.mem_iUnion.mp (hs (Subtype.property _))
  choose r hr using hh
  exact ⟨c,r,hr⟩

omit [FiniteDimensional ℂ V] in
theorem raise_weight (e : Y * X - X * Y = X) (a : ℂ) (v : V)
    (h : v ∈ Y.maxGenEigenspace a) : X v ∈ Y.maxGenEigenspace (a+1) := by
  have eq : (Y - (a+1) • 1) * X = X * (Y - a • 1) := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,add_smul,one_smul,
      sub_eq_iff_eq_add.mp e]
    abel
  rw [End.mem_maxGenEigenspace] at h ⊢
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  have he := (show SemiconjBy X (Y - a • 1) (Y - (a+1) • 1) from eq.symm).pow_right n
  rw [← mul_apply_eq_comp,← he,mul_apply_eq_comp,hn,map_zero]

theorem rational_weights (r : Fin m → ℂ) :
    ∃ (f : ℂ →+ ℂ) (w : Weights m) (D : ℕ), 0 < D ∧ f 1 = D ∧ ∀ i, f (r i) = w i := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have h1 : p 1 = 1 := by simpa using LinearMap.congr_fun hp 1
  let d := fun i => (p (r i)).den
  let D := ∏ i, d i
  have hd : 0 < D := Finset.prod_pos fun i _ => Rat.den_pos _
  have h (i) : ∃ z : ℤ, (D : ℚ) * p (r i) = z := by
    obtain ⟨k,hk⟩ := (show d i ∣ D from Finset.dvd_prod_of_mem d (Finset.mem_univ i))
    refine ⟨k * (p (r i)).num,?_⟩
    rw [hk,mul_comm (d i),Nat.cast_mul,mul_assoc,Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]
  choose w hw using h
  let f := (Algebra.linearMap ℚ ℂ).comp ((D : ℚ) • p)
  refine ⟨f.toAddMonoidHom,w,D,hd,?_,fun i => ?_⟩
  · simp [f,h1]
  · simpa [f] using congrArg (algebraMap ℚ ℂ) (hw i)


end GRHull
end

end SourceWeights70

section SourceSingle
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {m : ℕ} {X Y : End ℂ V} {J : Subgroup (End ℂ V)ˣ}

theorem single_scale (b : Frame m V) (hc : UnitClosed J)
    (hy : Y ∈ tangent J) (e : Y * X - X * Y = X) :
    ∃ (c : Frame m V) (w : Weights m), tor c w ∈ J ∧ Up c w X 1 := by
  obtain ⟨c,r,hr⟩ := spectral_basis b Y
  obtain ⟨f,w,D,hd,h1,hw⟩ := rational_weights r
  obtain ⟨U,hU,hj⟩ := (linear_directions hc Y).mp hy
  refine ⟨c,w,?_,?_⟩
  · have ht : tor c w = GRChange.unit f Y (-Complex.log 2) := by
      apply scale_iff.mp
      intro i
      change GRChange.reflected f Y _ (c i) = _
      rw [GRChange.reflected,spectral_on _ _ _ _ (hr i),hw,mul_neg,← neg_mul,
        ← Int.cast_neg,Complex.exp_int_mul,Complex.exp_log (by norm_num)]
    rw [ht]
    exact GRChange.closed f hc hU hj _
  · have he : degree c w = spectral Y f := by
      apply c.ext
      intro i
      rw [degree_apply,spectral_on _ _ _ _ (hr i),hw]
    intro i j hij
    have h := degree_coord c w (X (c j)) i
    rw [he,spectral_on _ _ _ _ (raise_weight e _ _ (hr j)),map_smul,smul_eq_mul,
      map_add,hw,h1] at h
    have eq : w j + (D : ℤ) = w i := by exact_mod_cast (mul_right_cancel₀ hij h)
    omega


end GRHull
end

end SourceSingle

section SourceOptimize
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {b : Frame m V} {w : Weights m} {X : End ℂ V} {J U : Subgroup (End ℂ V)ˣ}

lemma raise_whole {g : (End ℂ V)ˣ} (h : Up b w (g.val - 1) 1) : Up b w g.val 0 := by
  simpa using (h.mono (show (0:ℤ) ≤ 1 by decide)).plus (one_up b w)

def raisingGroup (b : Frame m V) (w : Weights m) : Subgroup (End ℂ V)ˣ where
  carrier := {g | Up b w (g.val - 1) 1}
  one_mem' := by
    change Up b w (1 - 1) 1
    rw [sub_self]
    exact Shift.zero _ _ _ _ _
  mul_mem' := by
    intro g h hg hh
    change Up b w (g.val * h.val - 1) 1
    rw [show g.val * h.val - 1 = g.val * (h.val - 1) + (g.val - 1) by
      rw [mul_sub,mul_one]; abel]
    exact ((raise_whole hg).mul hh).plus hg
  inv_mem' := by
    intro g hg
    change Up b w ((g⁻¹).val - 1) 1
    rw [show (g⁻¹).val - 1 = -((g⁻¹).val * (g.val - 1)) by
      rw [mul_sub,mul_one,Units.inv_mul,neg_sub]]
    exact ((upper_inv (raise_whole hg)).mul hg).negate

variable [FiniteDimensional ℂ V]

theorem optimize (hc : UnitClosed J) (hw : tor b w ∈ J) (h : contracts U b w 1) :
    ∃ (c : Frame m V) (v : Weights m) (d : ℤ), optimal J U c v d := by
  have law : OptimalLaw := Conjectures.GeneralizedRamanujan.OptimalIntegralGrading

  obtain ⟨S,hs,hS⟩ := lattices m hc
  have good (b : Frame m V) (w : Weights m) (d : ℤ) (hd : 0 < d) (hw : tor b w ∈ J)
      (h : contracts U b w d) : ∃ P ∈ usable U J S, feasible P w d := by
    obtain ⟨L,hL,hl,hv⟩ := hS b w hw
    have he : feasible (L,edges U b) w d := ⟨hd,hl,(contract_iff _ _ _).mp h⟩
    exact ⟨_,⟨hL,⟨b,rfl,hv⟩,w,d,he⟩,he⟩
  obtain ⟨P,hp,_⟩ := good b w 1 (by decide) hw h
  obtain ⟨Q,hQ,v,d,hv,hm⟩ := choose_min law S hs (U := U) (J := J) ⟨P,hp⟩
  obtain ⟨c,he,ht⟩ := hQ.2.1
  refine ⟨c,v,d,hv.1,(contract_iff _ _ _).mpr ?_,⟨⟨_,ht v hv.2.1⟩,tor_scale _ _⟩,?_⟩
  · rw [← he]; exact hv.2.2
  · rintro a z k hk hz ⟨g,hg⟩
    have ht : tor a z ∈ J := (scale_iff.mp hg).symm ▸ g.property
    obtain ⟨R,hr,hR⟩ := good a z k hk ht hz
    exact (rate_le hv.1 hk).mp (hm R hr z k hR)


end GRHull
end

end SourceOptimize

section SourceNormal70
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {b : Frame m V} {w : Weights m} {X : End ℂ V} {J U : Subgroup (End ℂ V)ˣ}

theorem best_normal {d : ℤ} (hc : UnitClosed J)
    (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥)
    (h : optimal J U b w d) (a : (End ℂ V)ˣ) (ha : a ∈ J)
    (hn : ∀ u ∈ U, a⁻¹ * u * a ∈ U) : Up b w a.val 0 := by
  let _ := Module.Finite.of_basis b
  have hs : normalPart J J := ⟨le_rfl,fun _ hf _ hg => J.mul_mem (J.mul_mem hf hg) (J.inv_mem hf)⟩
  exact h.normalizes (common_of_flags (two_flags hc red) hs b w h.2.2.1 ⟨a,ha⟩) hn

theorem best_mem {d : ℤ} (h : optimal J U b w d) : tor b w ∈ J := by
  obtain ⟨g,hg⟩ := h.2.2.1
  rw [scale_iff.mp hg]
  exact g.property

theorem central_scale (a : Frame m V) (hc : UnitClosed J)
    (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥)
    (hx : X ∈ tangent J) (hn : IsNilpotent X) :
    ∃ (c : Frame m V) (v : Weights m), tor c v ∈ J ∧ Up c v X 1 ∧
      ∀ g ∈ J, Commute g.val X → Up c v g.val 0 := by
  let _ := Module.Finite.of_basis a
  obtain ⟨Y,hy,e⟩ := scaling hc red hx hn
  obtain ⟨b,w,hb,h⟩ := single_scale a hc hy e
  obtain ⟨u,hu⟩ := hn.isUnit_one_add
  have eq : u.val - 1 = X := by rw [hu]; abel
  have hs : Subgroup.zpowers u ≤ raisingGroup b w := by
    apply Subgroup.zpowers_le.mpr
    change Up b w (u.val - 1) 1
    rwa [eq]
  obtain ⟨c,v,d,hd⟩ := optimize hc hb (U := Subgroup.zpowers u) (fun _ hf => hs hf)
  refine ⟨c,v,best_mem hd,?_,fun g hg hX => best_normal hc red hd g hg ?_⟩
  · rw [← eq]
    exact (hd.2.1 u (Subgroup.mem_zpowers u)).mono (show 1 ≤ d from hd.1)
  · have comm : Commute g u := by
      apply Units.ext
      change g.val * u.val = u.val * g.val
      rw [hu,mul_add,add_mul,hX.eq,mul_one,one_mul]
    intro x hx
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [mul_assoc,← (comm.zpow_right k).eq,← mul_assoc,inv_mul_cancel,one_mul]
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩


end GRHull
end

end SourceNormal70

section SourceAugment
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.PolynomialFlow
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {X : End ℂ V} {J U : Subgroup (End ℂ V)ˣ}

def aug (U : Subgroup (End ℂ V)ˣ) :=
  Submodule.span ℂ (Set.range fun u : U => u.val.val - 1)

lemma aug_mem (g : (End ℂ V)ˣ) (hg : g ∈ U) : g.val - 1 ∈ aug U :=
  Submodule.subset_span ⟨⟨g,hg⟩,rfl⟩

lemma aug_tangent (h : Tang (points U) (both 1) (X,-X)) : X ∈ aug U := by
  by_contra he
  obtain ⟨l,hl,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  let L := l.comp (LinearMap.fst ℂ (End ℂ V) (End ℂ V))
  let p : Test (MatPair V) := MvPolynomial.X L - MvPolynomial.C (l 1)
  have e (a : MatPair V) : PolynomialFlow.read p a = l a.1 - l 1 := by
    simp [p,PolynomialFlow.read,L]
  have hz : ∀ a ∈ points U, PolynomialFlow.read p a = 0 := by
    rintro _ ⟨g,hg,rfl⟩
    rw [e,← map_sub]
    have hh := Submodule.mem_map_of_mem (f := l) (aug_mem g hg)
    rw [hp,Submodule.mem_bot] at hh
    exact hh
  have hd := h p hz
  have eq : (fun z : ℂ => PolynomialFlow.read p (both 1 + z • (X,-X))) = (fun z : ℂ => z * l X) := by
    funext z
    rw [e]
    change l (1 + z • X) - l 1 = _
    rw [map_add,map_smul,add_sub_cancel_left,smul_eq_mul]
  rw [eq] at hd
  exact hl (by simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (l X)).unique hd))

lemma tangent_sub [FiniteDimensional ℂ V] (hc : UnitClosed J) (hu : U ≤ J)
    (h : Tang (points U) (both 1) (X,-X)) : X ∈ tangent J := by
  obtain ⟨u,hh⟩ := tangent_direction hc (X := X) (by
    intro p hp
    apply h
    rintro _ ⟨g,hg,rfl⟩
    exact hp _ ⟨g,hu hg,rfl⟩)
  exact (linear_directions hc X).mpr ⟨_,hh,fun z => (u z).property⟩

def CentralLaw : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (U : Subgroup (Module.End ℂ V)ˣ), U ≠ ⊥ →
    (∀ g ∈ U, IsNilpotent (g.val - 1)) →
    ∃ X : Module.End ℂ V, X ≠ 0 ∧ IsNilpotent X ∧ (∀ g ∈ U, Commute g.val X) ∧
      ∀ p : MvPolynomial (Module.Dual ℂ (Module.End ℂ V × Module.End ℂ V)) ℂ,
        (∀ g ∈ U, MvPolynomial.eval (fun l => l (g.val, (g⁻¹).val)) p = 0) →
        HasDerivAt (fun t : ℂ => MvPolynomial.eval
          (fun l => l ((1, 1) + t • (X, -X))) p) 0 0

theorem first_stage (law : CentralLaw) (a : Frame m V) (hc : UnitClosed J)
    (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥)
    (hu : U ≤ J) (hne : U ≠ ⊥) (hp : unipotentPart U) :
    ∃ (b : Frame m V) (w : Weights m), tor b w ∈ J ∧
      (∀ u ∈ U, Up b w u.val 0) ∧ ∃ X ∈ aug U, X ≠ 0 ∧ Up b w X 1 := by
  let _ := Module.Finite.of_basis a
  obtain ⟨X,hx,hn,he,ht⟩ := law V U hne hp
  have ht' : Tang (points U) (both 1) (X,-X) := by
    intro p h
    exact ht p (fun g hg => h _ ⟨g,hg,rfl⟩)
  obtain ⟨b,w,hw,hr,hs⟩ := central_scale a hc red (tangent_sub hc hu ht') hn
  exact ⟨b,w,hw,fun g hg => hs g (hu hg) (he g hg),X,aug_tangent ht',hx,hr⟩


end GRHull
end

end SourceAugment

section SourceBlocks
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {X Y : End ℂ V} {J U : Subgroup (End ℂ V)ˣ}
    (b : Frame m V) (w : Weights m)

def blocks : End ℂ (End ℂ V) where
  toFun X := ∑ i, band b w (value w i) * X * band b w (value w i)
  map_add' := by intros; simp only [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; simp only [mul_smul_comm,smul_mul_assoc,Finset.smul_sum]; rfl

theorem blocks_apply (X : End ℂ V) (j : Fin m) :
    blocks b w X (b j) = band b w (w j) (X (b j)) := by
  have h : w j ∈ Set.range (value w) := by
    rw [value,Finset.range_orderEmbOfFin]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  obtain ⟨i,hi⟩ := h
  change (∑ i, band b w (value w i) * X * band b w (value w i)) (b j) = _
  rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [mul_apply_eq_comp,band_basis,hi]; simp [mul_apply_eq_comp]
  · intro k _ hk
    have h : w j ≠ value w k := fun he => hk ((value w).injective (he.symm.trans hi.symm))
    rw [mul_apply_eq_comp,band_basis]; simp [h]

theorem blocks_coord (X : End ℂ V) (i j : Fin m) :
    b.coord i (blocks b w X (b j)) = if w i = w j then b.coord i (X (b j)) else 0 := by
  have e : (b.coord i).comp (band b w (w j)) = if w i = w j then b.coord i else 0 := by
    apply b.ext
    intro k
    by_cases h : i = k
    · subst k
      split <;> simp_all [band_basis]
    simp only [LinearMap.comp_apply,band_basis]
    split_ifs <;> simp [Basis.coord_apply,h]
  rw [blocks_apply,← LinearMap.comp_apply,e]
  split <;> rfl

theorem blocks_one : blocks b w 1 = 1 := by
  apply b.ext
  intro i
  simp [blocks_apply,band_basis]

variable {b w}
theorem blocks_zero (h : Up b w X 1) : blocks b w X = 0 :=
  by
    change ∑ i, band b w (value w i) * X * band b w (value w i) = 0
    exact Finset.sum_eq_zero fun i _ => killed h (lt_add_of_pos_right (value w i) (by decide))

theorem blocks_weak {g : J} (hg : Scale b w g.val) (h : Up b w X 0) :
    Weak (fun n : ℕ => GRPoint.conj (g ^ n) X) (blocks b w X) := by
  let D := grading (g := g) b w hg
  have ht : D.triangular X := fun i j hij => killed h (by simpa using (value w).strictMono hij)
  have e : D.diagonal X = blocks b w X := by
    simp only [Grading.diagonal,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rfl
  rw [← e]
  exact D.diagonal_limit X ht

theorem blocks_mul (h : Up b w X 0) (k : Up b w Y 0) :
    blocks b w (X * Y) = blocks b w X * blocks b w Y := by
  let _ := Module.Finite.of_basis b
  let g : (⊤ : Subgroup (End ℂ V)ˣ) := ⟨tor b w,Subgroup.mem_top _⟩
  have hg : Scale b w g.val := tor_scale _ _
  have H : Up b w (X*Y) 0 := h.mul k
  apply (blocks_weak (g := g) hg H).ext
  simp_rw [GRPoint.conj_mul]
  exact (blocks_weak (g := g) hg h).mul (blocks_weak (g := g) hg k)


end GRHull
end

end SourceBlocks

section SourceProject70
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3 Filter Topology
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {X : End ℂ V} {J U : Subgroup (End ℂ V)ˣ}
    {b : Frame m V} {w : Weights m}

theorem blocks_pow (h : Up b w X 0) (n : ℕ) :
    Up b w (X ^ n) 0 ∧ blocks b w (X ^ n) = (blocks b w X) ^ n := by
  induction n with
  | zero => simp only [pow_zero,blocks_one,and_true]; exact one_up b w
  | succ n ih =>
    rw [pow_succ,pow_succ,blocks_mul ih.1 h,ih.2]
    exact ⟨ih.1.mul h,rfl⟩

def projectUnit (u : (End ℂ V)ˣ) (h : Up b w u.val 0) : (End ℂ V)ˣ :=
  ⟨blocks b w u.val, blocks b w (u⁻¹).val,
    by rw [← blocks_mul h (upper_inv h),Units.mul_inv,blocks_one],
    by rw [← blocks_mul (upper_inv h) h,Units.inv_mul,blocks_one]⟩

def projectHom (h : ∀ u ∈ U, Up b w u.val 0) : U →* (End ℂ V)ˣ where
  toFun u := projectUnit u.val (h u.val u.property)
  map_one' := Units.ext (blocks_one b w)
  map_mul' u v := Units.ext (blocks_mul (h u.val u.property) (h v.val v.property))

theorem projected_mem (hc : UnitClosed J) (ht : tor b w ∈ J)
    {u : (End ℂ V)ˣ} (hu : u ∈ J) (h : Up b w u.val 0) : projectUnit u h ∈ J := by
  let g : J := ⟨tor b w,ht⟩
  have hg : Scale b w g.val := tor_scale _ _
  let x := fun i : ℕ => (g ^ i).val * u * (g ^ i).val⁻¹
  have hx (i) : x i ∈ J :=
    J.mul_mem (J.mul_mem (g ^ i).property hu) (J.inv_mem (g ^ i).property)
  apply hc
  intro q hq
  have inv (i) : (x i)⁻¹ = (g ^ i).val * u⁻¹ * (g ^ i).val⁻¹ := by simp [x,mul_assoc]
  have e := polynomial_limit q (u := fun i _ => x i) (v := fun _ => projectUnit u h)
    (fun _ => blocks_weak (g := g) hg h)
    (fun _ => by simp_rw [inv]; exact blocks_weak (g := g) hg (upper_inv h))
  simp_rw [fun i => hq _ (hx i)] at e
  exact tendsto_nhds_unique e tendsto_const_nhds

theorem projected_unipotent (hp : unipotentPart U) (h : ∀ u ∈ U, Up b w u.val 0) :
    unipotentPart (projectHom h).range := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨n,hn⟩ := hp u.val u.property
  have hs := (h u.val u.property).minus (one_up b w)
  refine ⟨n,?_⟩
  change (blocks b w u.val.val - 1) ^ n = 0
  have he := (blocks_pow hs n).2
  rw [hn,map_zero,map_sub,blocks_one] at he
  exact he.symm

theorem projected_comm (h : ∀ u ∈ U, Up b w u.val 0)
    (g : (End ℂ V)ˣ) (hg : g ∈ (projectHom h).range) : Commute (tor b w) g := by
  obtain ⟨u,rfl⟩ := hg
  apply Units.ext
  change (tor b w).val * blocks b w u.val.val = blocks b w u.val.val * (tor b w).val
  apply entry_ext b
  intro i j
  unfold entry
  rw [mul_apply_eq_comp,mul_apply_eq_comp,tor_scale b w j,map_smul,map_smul,smul_eq_mul]
  change b.coord i (linearDiag b (fun i => (2:ℂ)^(-w i)) _) = _
  rw [diag_coord,blocks_coord]
  split
  next e => rw [e]
  next => simp


theorem projected_rank (h : ∀ u ∈ U, Up b w u.val 0) (hx : X ∈ aug U)
    (hne : X ≠ 0) (hr : Up b w X 1) :
    finrank ℂ (aug (projectHom h).range) < finrank ℂ (aug U) := by
  let _ := Module.Finite.of_basis b
  let L := (blocks b w).domRestrict (aug U)
  have hs : aug (projectHom h).range ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨_,⟨u,rfl⟩⟩,rfl⟩
    refine ⟨⟨_,aug_mem u.val u.property⟩,?_⟩
    change blocks b w (u.val.val - 1) = blocks b w u.val.val - 1
    rw [map_sub,blocks_one]
  have hk : LinearMap.ker L ≠ ⊥ := by
    intro e
    have he : (⟨X,hx⟩ : aug U) ∈ LinearMap.ker L := blocks_zero hr
    rw [e,Submodule.mem_bot] at he
    exact hne (congrArg Subtype.val he)
  have h₁ := Submodule.one_le_finrank_iff.mpr hk
  have h₂ := L.finrank_range_add_finrank_ker
  exact lt_of_le_of_lt (Submodule.finrank_mono hs) (by omega)


end GRHull
end

end SourceProject70

section SourceFixed70
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {b a c : Frame m V} {w v r t : Weights m} {J : Subgroup (End ℂ V)ˣ}

theorem degree_upper (h : Up a v (tor b w).val 0) : Up a v (degree b w) 0 := by
  change degree b w ∈ upperSpace a v
  by_contra he
  obtain ⟨l,hl,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  apply hl
  rw [degree,linearDiag_sum,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm _ (l _)]
  apply moment _ (fun i => (2:ℂ)^(-w i))
  · intro n
    have hh := Submodule.mem_map_of_mem (f := l)
      (show (tor b w).val ^ n ∈ upperSpace a v from (blocks_pow h n).1)
    rw [hp,Submodule.mem_bot,← Units.val_pow_eq_pow_val,← tor_pow] at hh
    change l (linearDiag b (fun i => (2:ℂ)^(-(n • w) i))) = 0 at hh
    rw [linearDiag_sum,map_sum] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm,Pi.smul_apply,nsmul_eq_mul,← mul_neg,mul_comm (n : ℤ),
      zpow_mul,zpow_natCast]
  · intro i j e
    rw [show w i = w j from neg_injective (dyadic_inj e)]

lemma equal_tor (h : degree b w = degree c r) : tor b w = tor c r := by
  symm
  apply scale_iff.mp
  intro j
  apply b.repr.injective
  ext i
  change b.coord i (linearDiag b (fun k => (2:ℂ)^(-w k)) (c j)) =
    b.coord i ((2:ℂ)^(-r j) • c j)
  rw [diag_coord,map_smul,smul_eq_mul]
  by_cases hz : b.coord i (c j) = 0
  · simp [hz]
  have e := degree_coord b w (c j) i
  rw [h,degree_apply,map_smul,smul_eq_mul] at e
  rw [show r j = w i by exact_mod_cast (mul_right_cancel₀ hz e)]

theorem fixed_split (hc : UnitClosed J) (P : Projector J)
    (hb : tor b w ∈ J) (ha : tor a v ∈ J) (h : Up a v (tor b w).val 0)
    (hf : Fits b w c r) (hk : Fits a v c t) :
    ∃ u : Frame m V, Fits b w u r ∧ Fits a v u t ∧ tor u r = tor b w ∧ tor u t ∈ J := by
  let _ := Module.Finite.of_basis b
  have hr := fits_difference hf
  obtain ⟨g,eg,hg⟩ := adjust hr
  let c₁ := translateFrame c g
  have h1 : Fits b w c₁ r :=
    fits_trans hf (fits_move (hg r (hr.mono (by decide))))
  have h2 : Fits a v c₁ t :=
    fits_trans hk (fits_move (hg t ((fits_shift hk (degree_upper h)).minus (diag_up _ _ _))))
  have et : tor c₁ r = tor b w := equal_tor (conjugate_degree eg)
  have ht : tor c₁ r ∈ J := et.symm ▸ hb
  obtain ⟨q,eq,hq⟩ := adjust (lift_degree hc P ha h2)
  have up := hq r (lift_other P ht (fits_self _ _) t)
  have low : Up c₁ (-r) q.val 0 :=
    hq _ (lift_other P (show tor c₁ (-r) ∈ J by rw [neg_tor];exact J.inv_mem ht) (fits_self _ _) t)
  refine ⟨translateFrame c₁ q,fits_trans h1 (fits_move up),
    fits_trans h2 (fits_move (hq t (lift_other P ha h2 t))),?_,?_⟩
  · exact (equal_tor (conjugate_degree (both_commute up low))).trans et
  · apply tor_mem _ _ hc
    rw [conjugate_degree eq]
    exact P.mem _


end GRHull
end

end SourceFixed70

section SourceJoin70
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {b a c : Frame m V} {w v r t : Weights m} {J U : Subgroup (End ℂ V)ˣ}

lemma same_blocks (he : tor c r = tor b w) {X : End ℂ V} (h : Up b w X 0)
    (k : Up c r X 0) : blocks c r X = blocks b w X := by
  let g : (⊤ : Subgroup (End ℂ V)ˣ) := ⟨tor b w,Subgroup.mem_top _⟩
  exact (blocks_weak (g := g) (scale_iff.mpr he) k).ext
    (blocks_weak (g := g) (tor_scale _ _) h)

lemma combine (hr : tor c r ∈ J) (ht : tor c t ∈ J)
    (h : ∀ u ∈ U, Up c r u.val 0)
    (k : ∀ u ∈ U, Up c t (blocks c r u.val - 1) 1) :
    ∃ v : Weights m, tor c v ∈ J ∧ contracts U c v 1 := by
  obtain ⟨z,hz⟩ := (Set.finite_range fun p : Fin m × Fin m => t p.1 - t p.2).bddAbove
  let n := z.toNat + 1
  refine ⟨n • r + t,?_,?_⟩
  · rw [show tor c (n • r + t) = tor c (n • r) * tor c t from Units.ext (diag_mul _ _ _),tor_pow]
    exact J.mul_mem (J.pow_mem hr n) ht
  intro u hu i j hij
  have e := ((h u hu).minus (one_up c r)) i j hij
  simp only [Pi.add_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul]
  by_cases he : r i = r j
  · have ht := k u hu i j (by
      rw [LinearMap.sub_apply,map_sub,blocks_coord]; simp only [he,ite_true]
      rwa [LinearMap.sub_apply,map_sub] at hij)
    rw [he]
    omega
  · have hf : t j - t i ≤ z := hz ⟨(j,i),rfl⟩
    have hm := mul_le_mul_of_nonneg_left (show r j + 1 ≤ r i by omega)
      (Int.natCast_nonneg n)
    rw [mul_add,mul_one] at hm
    have hn : z < (n:ℤ) := by unfold n;omega
    omega

theorem join_stage (hc : UnitClosed J)
    (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥)
    (hb : tor b w ∈ J) (h : ∀ u ∈ U, Up b w u.val 0)
    (ha : tor a v ∈ J) (hk : contracts (projectHom h).range a v 1) :
    ∃ (c : Frame m V) (t : Weights m), tor c t ∈ J ∧ contracts U c t 1 := by
  let _ := Module.Finite.of_basis b
  obtain ⟨d,s,k,hd⟩ := optimize hc ha hk
  have hu : Up d s (tor b w).val 0 := by
    apply best_normal hc red hd _ hb
    intro g hg
    rw [mul_assoc,← (projected_comm h g hg).eq,← mul_assoc,inv_mul_cancel,one_mul]
    exact hg
  obtain ⟨P⟩ := projector hc red
  obtain ⟨e,p,q,hf,hl⟩ := common_basis b d w s
  obtain ⟨c,hr,ht,he,hm⟩ := fixed_split hc P hb (best_mem hd) hu hf hl
  refine ⟨c,combine (he.symm ▸ hb) hm (fun u hu => fits_shift hr (h u hu)) ?_⟩
  intro u hu
  rw [same_blocks he (h u hu) (fits_shift hr (h u hu))]
  exact fits_shift ht ((hd.2.1 _ ⟨⟨u,hu⟩,rfl⟩).mono (show 1 ≤ k from hd.1))


end GRHull
end

end SourceJoin70

section SourceInitial70
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {J U : Subgroup (End ℂ V)ˣ}

theorem contract_all (a : Frame m V) (hc : UnitClosed J)
    (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥)
    (hu : U ≤ J) (hp : unipotentPart U) :
    ∃ (b : Frame m V) (w : Weights m), tor b w ∈ J ∧ contracts U b w 1 := by
  let _ := Module.Finite.of_basis a
  induction n : finrank ℂ (aug U) using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases ht : U = ⊥
    · refine ⟨a,0,?_,?_⟩
      · rw [show tor a 0 = 1 from Units.ext (diag_zero a)]
        exact J.one_mem
      · intro u hu
        rw [ht,Subgroup.mem_bot] at hu
        rw [hu,Units.val_one,sub_self]
        exact Shift.zero _ _ _ _ _
    obtain ⟨b,w,hw,h,X,hx,hne,hr⟩ :=
      first_stage Conjectures.GeneralizedRamanujan.CentralUnipotentDirection a hc red hu ht hp
    have hs : (projectHom h).range ≤ J := by
      rintro _ ⟨u,rfl⟩
      exact projected_mem hc hw (hu u.property) (h _ u.property)
    have hl := projected_rank h hx hne hr
    rw [n] at hl
    obtain ⟨c,v,hc',hk⟩ := ih _ hl hs (projected_unipotent hp h) rfl
    exact join_stage hc red hw h hc' hk

variable {F : Type} [Field F] {B : MatrixFrame F m}

theorem neutral_initial (h : GeomReductive (neutral B)) : initial B.J B.J m :=
  fun _ hu _ hp => contract_all (Pi.basisFun ℂ (Fin m)) (GRMirror.closed_inside B.closed)
    (neutral_reduced h) hu hp

theorem neutral_parabolic (h : GeomReductive (neutral B)) : ParabolicLaw B.G B.J :=
  parabolic_initial h (neutral_initial h)

end GRHull
end


end SourceInitial70
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)

open GRPoint GRTrace WordComparison
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J n)
    (red : GeomReductive (neutral B))
    (hf : BundleFinite k I J Λ)
    (r : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)

include red hf r ha hi hπ hne hℓ in
theorem contraction_spectrum :
    {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz (fun K => wordOperator (L K)) E} =
    GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
      AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s} :=
  full_spectrum k I J Λ hr hc hu hz _ (GRHull.neutral_split red) (reduce_groups (frame_closed B) (GRMirror.complete _) (GRHull.neutral_parabolic red)) hf r
    (fun K => component_leg B _ (r K) (ha K))
    (fun K => inertia_leg B _ (hi K)) hπ hne hℓ

include red hf r ha hi hπ hne hℓ in
theorem contraction_spectrum_nonempty (hg : GloballyGeneric G k π e)
    (K : BundleLevel G.group.adelic) :
    ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s := by
  obtain ⟨E,hE⟩ := generic_occurring k I J Λ hr hc hu hz (fun K => wordOperator (L K)) hf r hπ hg K
  obtain ⟨s,hs,_⟩ := Set.ext_iff.mp (leg_spectrum k I J Λ hr hc hu hz L (GRHull.neutral_split red) (GRMirror.complete _) (GRHull.neutral_parabolic red) hf r ha hi hπ hne hℓ) E |>.mp hE
  exact ⟨s,hs⟩

end
end ResearchSupport.Defs.Ramanujan.C3
