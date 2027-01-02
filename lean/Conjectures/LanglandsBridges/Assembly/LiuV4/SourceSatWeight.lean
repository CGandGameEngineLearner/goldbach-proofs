import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceSatTorus
namespace LiuGlobalTransfer.SatTw
open SatakeData SatakeData.Reverse LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN SatakeCount
open SatakeData.Descent Parabolic
set_option maxHeartbeats 6000000
noncomputable section
variable {K E k : Type} [Field K] [Field E] [Field k] {n r q : ℕ}
  (P : PlaceData K E n) {w : Fin n → Lattice r} (hd : P.Diagonals w) (t : P.Fˣ)

theorem twistedWeight (p : ℕ) [Fact p.Prime] [CharP E p]
    (ht : Digits P.F P.O t q) (hu : HasParameter P.F P.O t)
    (ι : k ≃+* ℂ) (ψ : P.H →* ℂˣ)
    (tor : ∀ x : P.H, ∀ m : ℕ, 0 < m → x^m=1 → ψ x=1)
    (triv : ∀ x ∈ P.C, ψ x = 1) (D : Finset (Lattice r × Lattice r)) (h : Lattice r)
    (diag : P.Diagonals w) :
    ∃ a : Fin r → kˣ, Spherical.t ι a = ψ.comp (embed P diag t) ∧
    ∀ (s : P.Fˣ), Digits P.F P.O s q → HasParameter P.F P.O s →
    ∀ (z : Fin r → kˣ) (φ : P.H → ℂ),
    P.normSection w h s φ (weight ι q D h z) →
    P.normSection w h s (fun x => (ψ x).val * φ x) (weight ι q D h (a*z)) := by
  obtain ⟨a,ha⟩ := Spherical.exists_t ι (ψ.comp (embed P diag t))
  refine ⟨a,ha,?_⟩
  intro s hs hv z φ norm
  have n₀ := InnerFlag.norm_change P diag ht hv hu norm
  apply InnerFlag.norm_change P diag hs hu hv
  intro x e hx b hb
  let i : Spherical.Xi w P.σ := Multiplicative.ofAdd ⟨e,P.stable_shape ht (parameter_inv hu) hx⟩
  let d := embed P diag t i
  have st : d⁻¹*x ∈ stages P.H (SatakeData.grade w h) 1 :=
    (shape_iff (P.torEl_val diag t ⟨e,P.stable_shape ht (parameter_inv hu) hx⟩)).mp hx
  have val : ψ x = ψ d := by
    have hh := stageTrivial P p ψ tor _ _ st
    rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at hh
  have ce : (ψ d).val = ι (chi a e).val := by
    change (ψ.comp (embed P diag t) i).val = _
    rw [← ha,Spherical.t_val]
    rfl
  have mul : chi (a*z) e = chi a e * chi z e := by
    simp only [chi,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]
  dsimp only
  rw [map_mul,triv b hb,mul_one,val,ce,n₀ x e hx b hb,weight_chi,weight_chi,mul,
    Units.val_mul,map_mul,mul_assoc]
#print axioms twistedWeight
end
end LiuGlobalTransfer.SatTw
