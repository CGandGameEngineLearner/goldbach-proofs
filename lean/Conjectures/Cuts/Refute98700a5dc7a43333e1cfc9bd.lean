import Mathlib

namespace LB4.Counter
open scoped Classical
noncomputable section
abbrev P (F : Type) [Field F] := {v : ValuationSubring F // IsDiscreteValuationRing v}
variable {F : Type} [Field F]
abbrev K (v : P F) := v.val.valuation.Completion
abbrev O (v : P F) := (Valued.v (R := K v)).valuationSubring
abbrev A (F : Type) [Field F] := RestrictedProduct K (fun v : P F => (O v : Set (K v))) Filter.cofinite
abbrev J := Fin 2
abbrev I := J × J

/-- The value of an adelic matrix unit at a second place cannot have
all entries equal to one. Here the type inferred for mat is a function
type, so its unannotated one is the pointwise constant function. -/
theorem noAway (v w : P F) (hw : w ≠ v) (g : (Matrix I I (A F))ˣ) :
    let M := Matrix I I (A F)
    let mat := fun (v : P F) (g : Mˣ) => (fun i j => g.val i j v : Matrix I I (K v))
    ¬ (∀ w : P F, w ≠ v → mat w g = 1) := by
  intro M mat e
  have h (i j : I) : g.val i j w = 1 := congrFun (congrFun (e w hw) i) j
  let a : I := (0,0)
  let b : I := (0,1)
  have ne : b ≠ a := by decide
  let ev : A F →+* K w :=
    { toFun := fun x => x w
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have q : ev.mapMatrix g.val * ev.mapMatrix g.inv = 1 := by
    rw [← map_mul, g.val_inv, map_one]
  have r : (ev.mapMatrix g.val * ev.mapMatrix g.inv) a a =
      (ev.mapMatrix g.val * ev.mapMatrix g.inv) b a := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change g.val a i w * _ = g.val b i w * _
    rw [h,h]
  rw [q,Matrix.one_apply_eq,Matrix.one_apply_ne ne] at r
  exact one_ne_zero r

theorem places (k : Type) [Field k] : ∃ v w : P (RatFunc k), w ≠ v := by
  let v : P (RatFunc k) := ⟨(RatFunc.inftyValuation k).valuationSubring,by infer_instance⟩
  let w : P (RatFunc k) := ⟨((Polynomial.idealX k).valuation (RatFunc k)).valuationSubring,
    by infer_instance⟩
  have h : RatFunc.X ∈ w.val := by
    change (Polynomial.idealX k).valuation (RatFunc k) RatFunc.X ≤ 1
    rw [Polynomial.valuation_X_eq_neg_one]
    simp
  refine ⟨v,w,fun hw => ?_⟩
  rw [hw] at h
  change RatFunc.inftyValuation k RatFunc.X ≤ 1 at h
  rw [RatFunc.inftyValuation.X] at h
  simp at h

open Matrix
abbrev D (F : Type) := Matrix J J F
theorem central (x : D F) (h : ∀ y : D F, x*y = y*x) :
    ∃ t : F, x = algebraMap F (D F) t :=
  (Algebra.IsCentral.mem_center_iff F).mp (Subalgebra.mem_center_iff.mpr fun y => (h y).symm)

theorem simple (x : D F) (hx : x ≠ 0) :
    ∃ (m : ℕ) (u w : Fin m → D F), ∑ i, u i * x * w i = 1 := by
  have nz : ∃ i j, x i j ≠ 0 := by
    by_contra! h
    exact hx (Matrix.ext fun i j => h i j)
  obtain ⟨i,j,n⟩ := nz
  refine ⟨2,fun r => single r i (x i j)⁻¹,fun r => single j r 1,?_⟩
  simp only [single_mul_mul_single,inv_mul_cancel₀ n,mul_one,Matrix.sum_single_one]

theorem constants (i j r : I) :
    let b := Matrix.stdBasis F J J
    b.repr (b i * b j) r = if i.2 = j.1 ∧ r = (i.1,j.2) then (1 : F) else 0 := by
  intro b
  have e : b i * b j = if i.2 = j.1 then b (i.1,j.2) else 0 := by
    have p (a : I) : b a = Matrix.single a.1 a.2 1 := Matrix.stdBasis_eq_single F _ _
    rw [p i,p j,p (i.1,j.2)]
    by_cases h : i.2 = j.1
    · rw [ite_eq_left h,h,Matrix.single_mul_single_same,one_mul]
    · rw [ite_eq_right h,Matrix.single_mul_single_of_ne _ _ _ _ h]
  rw [e]
  split
  · rename_i he
    rw [b.repr_self,Finsupp.single_apply]
    simp [he,eq_comm]
  · rename_i he
    simp [he]

def emb (v : P F) : F →+* K v :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v.val.valuation).symm.toRingHom

theorem split (v : P F) :
    let b := Matrix.stdBasis F J J
    let B := Matrix.stdBasis (K v) J J
    (∀ i j : I, B i * B j = ∑ r : I, emb v (b.repr (b i * b j) r) • B r) ∧
    ∀ y : D (K v), ∃! a : I → K v, y = ∑ i : I, a i • B i := by
  intro b B
  constructor
  · intro i j
    conv_lhs => rw [← B.sum_repr (B i * B j)]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [b,B]
    rw [constants,constants]
    split <;> simp
  intro y
  refine ⟨fun i => B.repr y i, (B.sum_repr y).symm, ?_⟩
  intro a ha
  change y = ∑ i, a i • B i at ha
  rw [ha]
  exact (B.repr_sum_self a).symm

section
variable {G : Type}
def line (G : Type) : Submodule ℂ (G → ℂ) := Submodule.span ℂ {(1 : G → ℂ)}
theorem member : (1 : G → ℂ) ∈ line G := Submodule.subset_span (Set.mem_singleton _)
theorem constant {f : G → ℂ} (h : f ∈ line G) (x y : G) : f x = f y := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  rfl
theorem irreducible (Z : Submodule ℂ (G → ℂ)) (h : Z ≤ line G) : Z = ⊥ ∨ Z = line G := by
  by_cases he : Z = ⊥
  · exact Or.inl he
  obtain ⟨f,hf,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (h hf)
  have nz : c ≠ 0 := fun e => nf (by rw [e,zero_smul])
  right
  apply le_antisymm h
  apply Submodule.span_le.mpr
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  change (1 : G → ℂ) ∈ Z
  simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using Z.smul_mem c⁻¹ hf
end
end
end LB4.Counter

set_option maxHeartbeats 1800000 in
theorem Conjectures.Cuts.Refute98700a5dc7a43333e1cfc9bd : ¬ (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ)
      (D : Type) [Ring D] [Algebra F D],
    let J := Fin n
    let I := J × J
    ∀ b : Module.Basis I F D,
    0 < n →
    (∀ x : D, (∀ y : D, x*y = y*x) → ∃ t : F, x = algebraMap F D t) →
    (∀ x : D, x ≠ 0 → ∃ (m : ℕ) (u w : Fin m → D), ∑ i, u i * x * w i = 1) →
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    let emb := fun (v : P) (x : F) => (↑(WithVal.toVal v.val.valuation x) : K v)
    let C := fun (d : Bool) (i j r : I) =>
      if d then b.repr (b i * b j) r else
        if i.2 = j.1 ∧ r = (i.1,j.2) then (1 : F) else 0
    let M := Matrix I I A
    let mat := fun (v : P) (g : Mˣ) => (fun i j => g.val i j v : Matrix I I (K v))
    ∃ H : Bool → Subgroup Mˣ,
    (∀ d g, g ∈ H d ↔ ∃ x : (I → A), ∀ v i j,
      mat v g i j = ∑ r : I, x r v * emb v (C d r j i)) ∧
    let G := fun d => ↥(H d)
    let Sub := fun d => Submodule ℂ (G d → ℂ)
    let tr := fun d (h : G d) (f : G d → ℂ) (g : G d) => f (g*h)
    let rat := fun d (g : G d) => ∀ i j, ∃ t : F, ∀ v, mat v g.val i j = emb v t
    let level := fun d (S : Finset P) (a : ∀ v, (K v)ˣ) (g : G d) =>
      (∀ v i j, mat v g.val i j ∈ O v ∧ mat v (g⁻¹).val i j ∈ O v) ∧
      ∀ v ∈ S, ∀ i j, (mat v g.val i j - (1 : Matrix I I (K v)) i j) / (a v).val ∈ O v
    let stable := fun d (X : Sub d) => ∀ f ∈ X, ∀ h, tr d h f ∈ X
    let fixed := fun d (Y : Sub d) (B : G d → Prop) (f : G d → ℂ) =>
      ∀ h, B h → tr d h f - f ∈ Y
    let adm := fun d (X Y : Sub d) =>
      ∀ (S : Finset P) (a : ∀ v, (K v)ˣ), ∃ T : Finset (G d → ℂ),
        ∀ f ∈ X, fixed d Y (level d S a) f →
          ∃ t ∈ Submodule.span ℂ (T : Set (G d → ℂ)), f - t ∈ Y
    let autoRep := fun d (X Y : Sub d) =>
      Y < X ∧ stable d X ∧ stable d Y ∧
      (∀ Z : Sub d, stable d Z → Y ≤ Z → Z ≤ X → Z = Y ∨ Z = X) ∧
      (∀ f ∈ X, ∀ g, rat d g → ∀ h, f (g*h) = f h) ∧
      (∀ f ∈ X, ∃ S a, fixed d ⊥ (level d S a) f) ∧ adm d X ⊥ ∧ adm d X Y
    let R := fun v => Matrix J J (K v)
    let model := fun (v : P) (B : I → R v) =>
      (∀ i j, B i * B j = ∑ r : I, emb v (C true i j r) • B r) ∧
      ∀ y : R v, ∃! a : I → K v, y = ∑ i : I, a i • B i
    let std := fun (v : P) (i : I) =>
      (fun a b => if (a,b) = i then 1 else 0 : Matrix J J (K v))
    let loc := fun d (v : P) (B : I → R v) (u : (R v)ˣ) (g : G d) =>
      (∀ w : P, w ≠ v → mat w g.val = 1) ∧
      ∀ j : I, u.val * B j = ∑ i : I, mat v g.val i j • B i
    let Kv := fun d (v : P) (B : I → R v) (g : G d) =>
      ∃ u : (R v)ˣ, loc d v B u g ∧ ∀ i j, u.val i j ∈ O v ∧ u.inv i j ∈ O v
    let good := fun d (X Y : Sub d) v B =>
      ∃ f ∈ X, f ∉ Y ∧ fixed d Y (Kv d v B) f
    let eig := fun d (X Y : Sub d) (v : P) (B : I → R v) (u : (R v)ˣ) (z : ℂ) =>
      let U := Kv d v B
      let reps := fun (h : G d) (T : Finset (G d)) =>
        (∀ t ∈ T, ∃ a b, U a ∧ U b ∧ t = a*h*b) ∧
        (∀ y, (∃ a b, U a ∧ U b ∧ y = a*h*b) ↔ ∃! t, t ∈ T ∧ U (t⁻¹*y))
      (∃ h, loc d v B u h) ∧ ∀ h, loc d v B u h →
        (∃ T, reps h T) ∧ ∀ T, reps h T →
          ∀ f ∈ X, fixed d Y U f → (∑ t ∈ T, tr d t f) - z • f ∈ Y
    ∀ X Y, autoRep true X Y →
    let U := {v : P | ∃ B, model v B ∧ good true X Y v B}
    Uᶜ.Finite ∧
    ∃ (Z W : Sub false) (f : G false → ℂ),
      autoRep false Z W ∧ f ∈ Z ∧ f ∉ W ∧
      ∀ v ∈ U, fixed false W (Kv false v (std v)) f ∧
        ∀ B, model v B → good true X Y v B ∧
          ∀ u : (R v)ˣ, ∃ z : ℂ, eig true X Y v B u z ∧ eig false Z W v (std v) u z) := by
  classical
  intro hyp
  let k := ZMod 2
  let F := RatFunc k
  obtain ⟨v,w,hw⟩ := LB4.Counter.places k
  obtain ⟨H,_,transfer⟩ := hyp k F 2 (LB4.Counter.D F)
    (Matrix.stdBasis F (Fin 2) (Fin 2)) (by decide) LB4.Counter.central LB4.Counter.simple
  let G := ↥(H true)
  let X := LB4.Counter.line G
  have hx : (1 : G → ℂ) ∈ X := LB4.Counter.member
  have nx : (1 : G → ℂ) ∉ (⊥ : Submodule ℂ (G → ℂ)) := by
    rw [Submodule.mem_bot]
    exact one_ne_zero
  have inv (f : G → ℂ) (hf : f ∈ X) (g : G) : (fun h => f (h*g)) = f :=
    funext fun h => LB4.Counter.constant hf _ _
  have result := transfer X ⊥ (by
    refine ⟨lt_of_le_of_ne bot_le (fun e => nx (e.symm ▸ hx)), ?_, ?_,
      fun Z _ _ hz => LB4.Counter.irreducible Z hz, ?_, ?_, ?_, ?_⟩
    · intro f hf g
      change (fun h => f (h*g)) ∈ X
      rw [inv f hf]
      exact hf
    · intro f hf g
      rw [Submodule.mem_bot] at hf
      subst f
      exact Submodule.zero_mem _
    · intro f hf g _ h
      exact LB4.Counter.constant hf _ _
    · intro f hf
      refine ⟨∅,fun _ => 1,fun g _ => ?_⟩
      change (fun h => f (h*g)) - f ∈ (⊥ : Submodule ℂ (G → ℂ))
      rw [inv f hf,sub_self]
      exact Submodule.zero_mem _
    all_goals
      intro S a
      refine ⟨{1},fun f hf _ => ⟨f,?_,by simp⟩⟩
      rw [Finset.coe_singleton]
      exact hf)
  obtain ⟨_,Z,W,f,_,_,_,allPlaces⟩ := result
  let B := Matrix.stdBasis (LB4.Counter.K v) (Fin 2) (Fin 2)
  have atv := allPlaces v (by
    refine ⟨B,LB4.Counter.split v,1,hx,nx,fun g _ => ?_⟩
    change (1 : G → ℂ) - 1 ∈ (⊥ : Submodule ℂ (G → ℂ))
    rw [sub_self]
    exact Submodule.zero_mem _)
  obtain ⟨z,hz,_⟩ := (atv.2 B (LB4.Counter.split v)).2 1
  obtain ⟨g,ho,_⟩ := hz.1
  exact LB4.Counter.noAway v w hw g.val ho
