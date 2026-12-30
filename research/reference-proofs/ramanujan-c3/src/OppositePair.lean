import RankMatrices
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

structure Pair (T : TorusChart r J) (a : Weight r) where
  ρ : SL K →* GLPoints n K
  pos : RootMap T J a (fun x => ρ (up x))
  neg : RootMap T J (-a) (fun x => ρ (low x))

namespace Pair
variable (p : Pair T a)

theorem faithful_up : Function.Injective (fun x => p.ρ (up x)) := by
  obtain ⟨q,hq⟩ := p.pos.2.2.2.2.2.1
  intro x y e
  dsimp only at hq
  have h := hq x
  change p.ρ (up x) = p.ρ (up y) at e
  rw [e,hq] at h
  exact h.symm

theorem flip_inside (z : Kˣ) : p.ρ (flip z) ∈ J := by
  rw [flip_formula,map_mul,map_mul]
  exact J.mul_mem (J.mul_mem (p.pos.2.2.2.1 _) (p.neg.2.2.2.1 _)) (p.pos.2.2.2.1 _)

theorem flip_action (t : SplitPoints r K) (z : Kˣ) :
    T.t t * p.ρ (flip z) * (T.t t)⁻¹ = p.ρ (flip (wtEval a t * z)) := by
  let g := (MulAut.conj (T.t t)).toMonoidHom
  change g (p.ρ _) = _
  have hu (x : K) : g (p.ρ (up x)) = p.ρ (up ((wtEval a t : K) * x)) :=
    p.pos.2.2.2.2.2.2 t x
  have hl (x : K) : g (p.ρ (low x)) = p.ρ (low ((wtEval (-a) t : K) * x)) :=
    p.neg.2.2.2.2.2.2 t x
  simp only [flip_formula,map_mul,hu,hl]
  simp [show wtEval (-a) t = (wtEval a t)⁻¹ by simp [wtEval],mul_comm]

end Pair
