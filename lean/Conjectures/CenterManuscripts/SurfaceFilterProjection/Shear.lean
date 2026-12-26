import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Jet
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.Final
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxTilt

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg

abbrev rad (G : Cfg) (i : Fin G.n) := ((G.τ i).r : ℚ)
abbrev ratB (G : Cfg) (i : Fin G.n) := ((G.τ i).b : ℚ)
abbrev scale (G : Cfg) (j : ℕ) := (G.Dc:ℚ)^j

structure Chart (W : ℕ → Prop) where
  G : Cfg
  ok : G.Ok (fun _ => True)
  hd : 1 ≤ G.d
  η : ℤ
  hη : 0 < η
  ev : Even η
  L : ℤ[X]
  tilt : ∀ i, G.fQ i ^ 2 ∣ toQ L - C (η * ratB G i / rad G i) * G.ρ i
  τ : Fin G.n → Test
  pt : ∀ i, G.τ i = eraseTest (τ i)
  pos : ∀ i, 0 < (G.τ i).r
  reg : ∀ i, Regular (τ i)
  read : ∀ (e : ℕ) (p q : P3), p.IsHomogeneous G.d → q.IsHomogeneous (G.d+2) →
    (∀ i, (adj η (τ i)).val p q e = 0) → W e
  write : ∀ e, W e → ∀ N : ℕ, ∃ (w : List (Fin 3)) (p q q' : P3),
    Reduced w ∧ N ≤ w.length ∧ mlow G.k (wmat w - 1) ∧
    Entries G.d w p (MvPolynomial.C η * p) q q' ∧ ∀ i, (adj η (τ i)).val p (sharp η q q') e = 0

theorem chart_exists (W : ℕ → Prop) (hW : REPred W) : Nonempty (Chart W) := by
  obtain ⟨d,ts,hc⟩ := circuit W hW
  obtain ⟨G,rfl,h,τ,hm,hτ⟩ := baseCfg d ts hc.ne hc.reg
  obtain ⟨p,hp⟩ := SubstEx.crt_fin (fun i => G.fQ i ^ 2)
    (fun i => C (ratB G i / rad G i) * G.ρ i) (fun i j hij => (h.cop i j hij).pow)
  obtain ⟨D,Q,hD,hQ⟩ := centres_clear p
  let η := 2*(D:ℤ)
  have he : η > 0 := by unfold η; positivity
  refine ⟨⟨G,h,hc.hd,η,he,even_two_mul _,C 2 * Q,?_,τ,hτ,?_,
    fun i => hc.reg _ ((hm _).mpr ⟨i,rfl⟩),?_,?_⟩⟩
  · intro i
    rw [toQ_mul, toQ_C, show toQ Q = _ from hQ]
    convert dvd_mul_of_dvd_right (hp i) (C (2 * (D:ℚ))) using 1
    simp only [η,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,div_eq_mul_inv,map_mul]
    ring
  · intro i; rw [hτ]; exact hc.pos (τ i) ((hm _).mpr ⟨i,rfl⟩)
  · intro e p q hp hq ht
    refine hc.read η he.ne' e p q hp hq fun t h => ?_
    obtain ⟨i,rfl⟩ := (hm _).mp h
    exact ht i
  · intro e h N
    obtain ⟨w,p,q,q',hw,hn,hl,he,ht⟩ := hc.write η he.ne' e h N
    exact ⟨w,p,q,q',hw,hn,hl,he,fun i => ht _ ((hm _).mpr ⟨i,rfl⟩)⟩

variable {W : ℕ → Prop} (S : Chart W)

namespace Chart
lemma bne (i : Fin S.G.n) : ratB S.G i ≠ 0 := by
  unfold ratB;rw [S.pt]; exact_mod_cast (S.reg i).2.1
lemma δ (i : Fin S.G.n) : rad S.G i + S.η ^ 2 * ratB S.G i ^ 2 ≠ (0:ℚ) := by
  intro hz
  have he : (S.G.τ i).r = - (S.η * (S.G.τ i).b) ^ 2 := by
    have : rad S.G i = - ((S.η:ℚ) * ratB S.G i) ^ 2 := by rw [mul_pow];linarith
    exact_mod_cast this
  have ha := S.ok.nonsq i
  have hb := S.pt i
  have hp := S.pos i
  rw [he] at hp
  nlinarith [sq_nonneg (S.η * (S.G.τ i).b)]
end Chart

end
end SFP
