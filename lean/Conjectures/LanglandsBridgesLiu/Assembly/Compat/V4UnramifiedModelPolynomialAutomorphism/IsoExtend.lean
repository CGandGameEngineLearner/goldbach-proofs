-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.IsoExtend.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 8eb1d3e521192e76c66766fa4f89738458eda147ab3100bf89acdccdd2037ff2.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ModelExtend

namespace V4UMPA
noncomputable section
open MvPolynomial

/-- Polynomial multiplication map on `Z m = Bool × Fin m × Fin m`. -/
def mulPoly (K : Type) [CommRing K] (m : ℕ) :
    Bool × Fin m × Fin m → MvPolynomial (Bool × Fin m × Fin m ⊕ Bool × Fin m × Fin m) K :=
  fun z =>
    if z.1 then
      ∑ k : Fin m, X (Sum.inl (true, z.2.1, k)) * X (Sum.inr (true, k, z.2.2))
    else
      ∑ k : Fin m, X (Sum.inr (false, z.2.1, k)) * X (Sum.inl (false, k, z.2.2))

lemma eval_mulPoly {K : Type} [CommRing K] {m : ℕ}
    (x y : (Matrix (Fin m) (Fin m) K)ˣ) (z : Bool × Fin m × Fin m) :
    eval (Sum.elim (matPt x) (matPt y)) (mulPoly K m z) = matPt (x * y) z := by
  unfold mulPoly
  cases z with
  | mk bl p =>
    cases bl
    · simp only [Bool.false_eq_true, ite_false, map_sum, map_mul, eval_X, Sum.elim_inl,
        Sum.elim_inr, matPt]
      change ∑ k : Fin m, y.inv p.1 k * x.inv k p.2 = (y.inv * x.inv) p.1 p.2
      rw [Matrix.mul_apply]
    · simp only [ite_true, map_sum, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, matPt]
      change ∑ k : Fin m, x.val p.1 k * y.val k p.2 = (x.val * y.val) p.1 p.2
      rw [Matrix.mul_apply]

private lemma eval_eval₂_C {K σ τ : Type} [CommRing K]
    (x : τ → K) (f : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    eval x (eval₂ C f p) = eval (fun i => eval x (f i)) p := by
  have h := MvPolynomial.hom_eval₂ p C (eval₂Hom (RingHom.id K) x) f
  rw [show (eval₂Hom (RingHom.id K) x).comp C = RingHom.id K from RingHom.ext fun c => by simp] at h
  exact h

/-- Helper: polynomial `p` in two groups of variables vanishes on `P × P` if it vanishes on
`H × H` and `vanIdeal H ≤ vanIdeal P`. -/
private lemma eval_prod_zero_of_dense
    {K : Type} [Field K] {n : ℕ}
    (H P : Subgroup (Matrix (Fin n) (Fin n) K)ˣ)
    (hdense : vanIdeal H ≤ vanIdeal P)
    (p : MvPolynomial (Bool × Fin n × Fin n ⊕ Bool × Fin n × Fin n) K)
    (hp : ∀ x ∈ H, ∀ y ∈ H, eval (Sum.elim (matPt x) (matPt y)) p = 0) :
    ∀ x ∈ P, ∀ y ∈ P, eval (Sum.elim (matPt x) (matPt y)) p = 0 := by
  have h1 : ∀ x ∈ H, ∀ y ∈ P, eval (Sum.elim (matPt x) (matPt y)) p = 0 := by
    intro x hx
    let q : MvPolynomial (Bool × Fin n × Fin n) K :=
      eval₂ (C : K →+* MvPolynomial (Bool × Fin n × Fin n) K)
        (Sum.elim (fun z => C (matPt x z)) X) p
    have hq_ev : ∀ y : (Matrix (Fin n) (Fin n) K)ˣ,
        eval (matPt y) q = eval (Sum.elim (matPt x) (matPt y)) p := fun y => by
      dsimp only [q]; rw [eval_eval₂_C]
      refine congrArg (fun f => eval f p) (funext fun s => by cases s <;> simp)
    have hq_mem : q ∈ vanIdeal H := fun y hy => (hq_ev y).trans (hp x hx y hy)
    intro y hy
    exact (hq_ev y).symm.trans (hdense hq_mem y hy)
  intro x hx y hy
  let q : MvPolynomial (Bool × Fin n × Fin n) K :=
    eval₂ (C : K →+* MvPolynomial (Bool × Fin n × Fin n) K)
      (Sum.elim X (fun z => C (matPt y z))) p
  have hq_ev : ∀ z : (Matrix (Fin n) (Fin n) K)ˣ,
      eval (matPt z) q = eval (Sum.elim (matPt z) (matPt y)) p := fun z => by
    dsimp only [q]; rw [eval_eval₂_C]
    refine congrArg (fun f => eval f p) (funext fun s => by cases s <;> simp)
  have hq_mem : q ∈ vanIdeal H := fun z hz => (hq_ev z).trans (h1 z hz y hy)
  exact (hq_ev x).symm.trans (hdense hq_mem x hx)

/-- Extend a bi-polynomial group homomorphism `ρ : H →* G₂` to a bi-polynomial group isomorphism
`φ : P ≃* G₂` once `H` is Zariski-dense in `P` and `ρ(H)` is Zariski-dense in `G₂`. -/
theorem extend_bipoly_iso
    {E : Type} [Field E] {n m : ℕ}
    (P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hHP : H ≤ P)
    (hP_van : ∀ g : (Matrix (Fin n) (Fin n) E)ˣ, (∀ f ∈ vanIdeal P, eval (matPt g) f = 0) → g ∈ P)
    (hdense_P : vanIdeal H ≤ vanIdeal P)
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (I₂ : Set (MvPolynomial (Bool × Fin m × Fin m) E))
    (hG₂_cut : ∀ y : (Matrix (Fin m) (Fin m) E)ˣ, y ∈ G₂ ↔ ∀ f ∈ I₂, eval (matPt y) f = 0)
    (ρ : H →* G₂)
    (hdense_G₂ : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ x : H, eval (matPt (ρ x).val) f = 0) → ∀ y ∈ G₂, eval (matPt y) f = 0)
    (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E)
    (hf_eq : ∀ (x : H) i, matPt (ρ x).val i = eval (matPt x.val) (f_E i))
    (hh_eq : ∀ (x : H) i, matPt x.val i = eval (matPt (ρ x).val) (h_E i)) :
    ∃ φ : P ≃* G₂,
      (∀ (x : H), φ ⟨x.val, hHP x.2⟩ = ρ x) ∧
      (∀ (x : P) i, matPt (φ x).val i = eval (matPt x.val) (f_E i)) ∧
      (∀ (y : G₂) i, matPt (φ.symm y).val i = eval (matPt y.val) (h_E i)) := by
  classical
  -- Step 1: `f_E` lands in `G₂` on all of `P`.
  have hf_unit : ∀ x ∈ P, ∃ g : (Matrix (Fin m) (Fin m) E)ˣ,
      matPt g = fun i => eval (matPt x) (f_E i) := fun x hx => by
    rw [← mem_unitEqs_iff]
    intro u hu
    let q : MvPolynomial (Bool × Fin n × Fin n) E := eval₂ C f_E u
    have hq_ev : ∀ z : (Matrix (Fin n) (Fin n) E)ˣ,
        eval (matPt z) q = eval (fun i => eval (matPt z) (f_E i)) u := fun z => eval_eval₂_C _ _ _
    have hq_H : q ∈ vanIdeal H := fun z hz => by
      rw [hq_ev]
      have he : (fun i => eval (matPt z) (f_E i)) = matPt (ρ ⟨z, hz⟩).val :=
        funext fun i => (hf_eq ⟨z, hz⟩ i).symm
      rw [he]
      exact (mem_unitEqs_iff _).mpr ⟨(ρ ⟨z, hz⟩).val, rfl⟩ u hu
    exact (hq_ev x).symm.trans (hdense_P hq_H x hx)
  choose φ_raw hφ_raw using fun x : P => hf_unit x.1 x.2
  have hφ_mem : ∀ x : P, φ_raw x ∈ G₂ := fun x => by
    rw [hG₂_cut]; intro p hp
    let q : MvPolynomial (Bool × Fin n × Fin n) E := eval₂ C f_E p
    have hq_ev : ∀ z : (Matrix (Fin n) (Fin n) E)ˣ,
        eval (matPt z) q = eval (fun i => eval (matPt z) (f_E i)) p := fun z => eval_eval₂_C _ _ _
    have hq_H : q ∈ vanIdeal H := fun z hz => by
      rw [hq_ev]
      have he : (fun i => eval (matPt z) (f_E i)) = matPt (ρ ⟨z, hz⟩).val :=
        funext fun i => (hf_eq ⟨z, hz⟩ i).symm
      rw [he]
      exact (hG₂_cut _).mp (ρ ⟨z, hz⟩).2 p hp
    rw [hφ_raw x, ← hq_ev x.1]
    exact hdense_P hq_H x.1 x.2
  -- Step 2: `h_E` lands in `P` on all of `G₂`.
  have hh_unit : ∀ y ∈ G₂, ∃ g : (Matrix (Fin n) (Fin n) E)ˣ,
      matPt g = fun i => eval (matPt y) (h_E i) := fun y hy => by
    rw [← mem_unitEqs_iff]
    intro u hu
    let q : MvPolynomial (Bool × Fin m × Fin m) E := eval₂ C h_E u
    have hq_ev : ∀ z : (Matrix (Fin m) (Fin m) E)ˣ,
        eval (matPt z) q = eval (fun i => eval (matPt z) (h_E i)) u := fun z => eval_eval₂_C _ _ _
    have hq_H : ∀ x : H, eval (matPt (ρ x).val) q = 0 := fun x => by
      rw [hq_ev]
      have he : (fun i => eval (matPt (ρ x).val) (h_E i)) = matPt x.val :=
        funext fun i => (hh_eq x i).symm
      rw [he]
      exact (mem_unitEqs_iff _).mpr ⟨x.val, rfl⟩ u hu
    exact (hq_ev y).symm.trans (hdense_G₂ q hq_H y hy)
  choose ψ_raw hψ_raw using fun y : G₂ => hh_unit y.1 y.2
  have hψ_mem : ∀ y : G₂, ψ_raw y ∈ P := fun y => by
    apply hP_van; intro p hp
    let q : MvPolynomial (Bool × Fin m × Fin m) E := eval₂ C h_E p
    have hq_ev : ∀ z : (Matrix (Fin m) (Fin m) E)ˣ,
        eval (matPt z) q = eval (fun i => eval (matPt z) (h_E i)) p := fun z => eval_eval₂_C _ _ _
    have hq_H : ∀ x : H, eval (matPt (ρ x).val) q = 0 := fun x => by
      rw [hq_ev]
      have he : (fun i => eval (matPt (ρ x).val) (h_E i)) = matPt x.val :=
        funext fun i => (hh_eq x i).symm
      rw [he]
      exact hp x.val (hHP x.2)
    rw [hψ_raw y, ← hq_ev y.1]
    exact hdense_G₂ q hq_H y.1 y.2
  -- Step 3: Helpers for unit equality from `matPt`.
  have hmatPt_inj : ∀ {r : ℕ} {a b : (Matrix (Fin r) (Fin r) E)ˣ},
      (∀ i, matPt a i = matPt b i) → a = b := fun h =>
    Units.ext (Matrix.ext fun i j => h (true, i, j))
  -- Step 4: Mutual inverses.
  have hleft : ∀ x : P, (⟨ψ_raw ⟨φ_raw x, hφ_mem x⟩, hψ_mem _⟩ : P) = x := fun x => by
    apply Subtype.ext; apply hmatPt_inj; intro i
    rw [hψ_raw, hφ_raw]
    let q : MvPolynomial (Bool × Fin n × Fin n) E := eval₂ C f_E (h_E i) - X i
    have hq_ev : ∀ z : (Matrix (Fin n) (Fin n) E)ˣ,
        eval (matPt z) q = eval (fun j => eval (matPt z) (f_E j)) (h_E i) - matPt z i := fun z => by
      dsimp only [q]; rw [map_sub, eval_X, eval_eval₂_C]
    have hq_H : q ∈ vanIdeal H := fun z hz => by
      rw [hq_ev]
      have he : (fun j => eval (matPt z) (f_E j)) = matPt (ρ ⟨z, hz⟩).val :=
        funext fun j => (hf_eq ⟨z, hz⟩ j).symm
      rw [he, ← hh_eq ⟨z, hz⟩ i, sub_self]
    exact sub_eq_zero.mp ((hq_ev x.1).symm.trans (hdense_P hq_H x.1 x.2))
  have hright : ∀ y : G₂, (⟨φ_raw ⟨ψ_raw y, hψ_mem y⟩, hφ_mem _⟩ : G₂) = y := fun y => by
    apply Subtype.ext; apply hmatPt_inj; intro i
    rw [hφ_raw, hψ_raw]
    let q : MvPolynomial (Bool × Fin m × Fin m) E := eval₂ C h_E (f_E i) - X i
    have hq_ev : ∀ z : (Matrix (Fin m) (Fin m) E)ˣ,
        eval (matPt z) q = eval (fun j => eval (matPt z) (h_E j)) (f_E i) - matPt z i := fun z => by
      dsimp only [q]; rw [map_sub, eval_X, eval_eval₂_C]
    have hq_H : ∀ x : H, eval (matPt (ρ x).val) q = 0 := fun x => by
      rw [hq_ev]
      have he : (fun j => eval (matPt (ρ x).val) (h_E j)) = matPt x.val :=
        funext fun j => (hh_eq x j).symm
      rw [he, ← hf_eq x i, sub_self]
    exact sub_eq_zero.mp ((hq_ev y.1).symm.trans (hdense_G₂ q hq_H y.1 y.2))
  -- Step 5: Multiplicativity on `P × P`.
  have hmul : ∀ x y : P, (⟨φ_raw (x * y), hφ_mem _⟩ : G₂) =
      ⟨φ_raw x, hφ_mem x⟩ * ⟨φ_raw y, hφ_mem y⟩ := fun x y => by
    apply Subtype.ext; apply hmatPt_inj; intro i
    change matPt (φ_raw (x * y)) i = matPt (φ_raw x * φ_raw y) i
    rw [hφ_raw (x * y), ← eval_mulPoly (φ_raw x) (φ_raw y) i]
    let f_l : MvPolynomial (Bool × Fin n × Fin n ⊕ Bool × Fin n × Fin n) E :=
      eval₂ C (mulPoly E n) (f_E i)
    let f_r : MvPolynomial (Bool × Fin n × Fin n ⊕ Bool × Fin n × Fin n) E :=
      eval₂ C (Sum.elim (fun j => rename Sum.inl (f_E j)) (fun j => rename Sum.inr (f_E j)))
        (mulPoly E m i)
    have hfl_ev : ∀ a b : (Matrix (Fin n) (Fin n) E)ˣ,
        eval (Sum.elim (matPt a) (matPt b)) f_l = eval (matPt (a * b)) (f_E i) := fun a b => by
      dsimp only [f_l]; rw [eval_eval₂_C]
      exact congrArg (fun f => eval f (f_E i)) (funext fun j => eval_mulPoly a b j)
    have hfr_ev : ∀ a b : (Matrix (Fin n) (Fin n) E)ˣ,
        eval (Sum.elim (matPt a) (matPt b)) f_r =
          eval (Sum.elim (fun j => eval (matPt a) (f_E j)) (fun j => eval (matPt b) (f_E j)))
            (mulPoly E m i) := fun a b => by
      dsimp only [f_r]; rw [eval_eval₂_C]
      refine congrArg (fun f => eval f (mulPoly E m i)) (funext fun s => by
        cases s with
        | inl j => change eval (Sum.elim (matPt a) (matPt b)) (rename Sum.inl (f_E j)) = _; rw [eval_rename]; rfl
        | inr j => change eval (Sum.elim (matPt a) (matPt b)) (rename Sum.inr (f_E j)) = _; rw [eval_rename]; rfl)
    have heq0 : ∀ a ∈ H, ∀ b ∈ H, eval (Sum.elim (matPt a) (matPt b)) (f_l - f_r) = 0 := by
      intro a ha b hb
      rw [map_sub, hfl_ev, hfr_ev]
      have ha_e : (fun j => eval (matPt a) (f_E j)) = matPt (ρ ⟨a, ha⟩).val :=
        funext fun j => (hf_eq ⟨a, ha⟩ j).symm
      have hb_e : (fun j => eval (matPt b) (f_E j)) = matPt (ρ ⟨b, hb⟩).val :=
        funext fun j => (hf_eq ⟨b, hb⟩ j).symm
      rw [ha_e, hb_e, eval_mulPoly]
      have hab : (⟨a * b, H.mul_mem ha hb⟩ : H) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      have h1 : eval (matPt (a * b)) (f_E i) = matPt (ρ ⟨a * b, H.mul_mem ha hb⟩).val i :=
        (hf_eq ⟨a * b, H.mul_mem ha hb⟩ i).symm
      rw [h1, hab, map_mul]; exact sub_self _
    have h0 := eval_prod_zero_of_dense H P hdense_P (f_l - f_r) heq0 x.1 x.2 y.1 y.2
    rw [map_sub, hfl_ev, hfr_ev] at h0
    have h1 := sub_eq_zero.mp h0
    change eval (matPt (x.1 * y.1)) (f_E i) = _
    rw [h1]
    refine congrArg (fun f => eval f (mulPoly E m i)) (funext fun s => by
      cases s with
      | inl j => exact (congrFun (hφ_raw x) j).symm
      | inr j => exact (congrFun (hφ_raw y) j).symm)
  let φ : P ≃* G₂ :=
    { toFun := fun x => ⟨φ_raw x, hφ_mem x⟩
      invFun := fun y => ⟨ψ_raw y, hψ_mem y⟩
      left_inv := hleft
      right_inv := hright
      map_mul' := hmul }
  refine ⟨φ, fun x => ?_, fun x i => congrFun (hφ_raw x) i, fun y i => congrFun (hψ_raw y) i⟩
  apply Subtype.ext; apply hmatPt_inj; intro i
  exact (congrFun (hφ_raw ⟨x.val, hHP x.2⟩) i).trans (hf_eq x i).symm

end
end V4UMPA
