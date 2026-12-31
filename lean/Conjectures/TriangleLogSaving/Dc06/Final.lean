import Conjectures.TriangleLogSaving.Dc06.Pack
import Conjectures.TriangleLogSaving.Dc06.Edges
import Conjectures.TriangleLogSaving.Dc06.Outcome
import Conjectures.TriangleLogSaving.Dc06.Sigma
import Conjectures.TriangleLogSaving.Dc06.Sums
import Conjectures.TriangleLogSaving.Dc06.Distribute

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill

open scoped Topology

open Lanes Wdg
variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}
variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}

theorem run : ∀ {m b r C J K Z N D : ℕ} {X V d δ u : ℝ} {M : ℕ → ℕ → ℕ}
    {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}, Env m K Z N D X V d δ u → Plan b r m C J M L R x y →
    100*(b:ℝ)*r ≤ m*u → (N:ℝ) ≤ 10^9*(gold N).card*(log Z)^2 →
    |((ends N D).card:ℝ)*rate X V d - sg N*X*(δ^2/2)| ≤ 2*u*sg N*X*δ^2 →
    ∀ ε : ℝ, 200*u ≤ ε/(b:ℝ)^2 → Success b r K N D V δ ε M := by
  intro m b r C J K Z N D X V d δ u M L R x y g f hm hp he ε hε
  obtain ⟨hE,ht,hg,hb⟩ := sums g f hm hp (sup_sg g.toSite) he
  let k := load m N X V d δ u
  have hk : 0 < k := Nat.pos_of_mul_pos_left ht
  obtain ⟨hv,hd⟩ := distribute f k _ ε hE ht (hb.trans hε)
  obtain ⟨v,hpath,hi⟩ := pack g f k rfl ht
  have bd {j : ℕ} (hj : j < C*k) : j/k < C := (Nat.div_lt_iff_lt_mul hk).mpr hj
  have hgr : ∀ c<C, Route m K Z N D X V d δ u (L c) (R c) :=
    fun c hc => build g (f.first c hc).2 (f.last c hc).2
  have hz (j : ℕ) (hj : j < C*k) (i : ℕ) (h : i ≤ 2*K) :=
    material g f hgr (bd hj) h (hpath j hj i h)
  refine ⟨hE,C*k,v,ht,hg,hv,?_,?_,?_⟩
  · intro j hj
    refine ⟨(hz j hj 0 (by omega)).2.2.2.1.mpr rfl,
      (hz j hj (2*K) le_rfl).2.2.2.2.1.mpr rfl,?_,?_,
      fun i h => (hz j hj i (by omega)).2.2.1⟩
    · rintro (_|i) h
      · exact (hz j hj 0 (by omega)).1
      · exact (hz j hj i (by omega)).2.1
    · intro i h
      obtain ⟨h1,h2⟩ := mem_Icc.mp h
      exact le_of_not_gt (mt (hz j hj i h2).2.2.2.1.mp (by omega))
  · rintro ⟨j,i⟩ ⟨hj,h1⟩ ⟨a,t⟩ ⟨ha,h2⟩ eq
    change j < C*k at hj
    change a < C*k at ha
    change i < 2*K+1 at h1
    change t < 2*K+1 at h2
    have h1' : i ≤ 2*K := by omega
    have h2' : t ≤ 2*K := by omega
    obtain ⟨hc,rfl,hp,hq⟩ := uniq g f hgr (bd hj) h1' (hpath j hj i h1')
      (bd ha) h2' (hpath a ha t h2') eq
    exact Prod.ext (hi j hj a ha i h1' hc hp hq) rfl
  · intro i h1 j h2
    have eq : ((range (C*k)).filter fun a => bin b V δ (v a 1) = i ∧
        bin b V δ (v a (2*K)) = j) =
        ((range (C*k)).filter fun a => x (a/k) = i ∧ y (a/k) = j) := by
      apply filter_congr
      intro a ha
      rw [mem_range] at ha
      rw [(hz a ha 0 (by omega)).2.2.2.2.2.1 rfl, (hz a ha (2*K) le_rfl).2.2.2.2.2.2 rfl]
    dsimp only
    rw [eq]
    exact hd i h1 j h2

end Spill
