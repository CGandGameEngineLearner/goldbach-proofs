import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxScale

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Sys
variable (S : Sys)

variable {b e n J A B : ℕ} {r : Z} {a u v : Word} {p q : Pt} {L : Tests}

/- Simultaneous fixed-time and varying-time versions of the corner comparison
in SurfaceFilterBarrier.Transfer and SurfaceFilterTrichotomy.FixedTransfer. -/
set_option maxHeartbeats 900000 in
lemma tall_compare {i : I} (H : S.Scale b e r n J (depth n L))
    (ha : a.length = 2*depth n L)
    (hu : Tall (width J (depth n L)) u) (hv : Tall (width J (depth n L)) v)
    (hr : Reduced (i::(a++u))) (hr' : Reduced (i::(a++v)))
    (hp : S.link (S.T b e r.1) e (i::(a++u)) p)
    (hq : S.link (S.T b e r.2) e (i::(a++v)) q)
    (hcong : ∀ j, extend r.1 p j ≡ extend r.2 q j [ZMOD modulus L]) :
    test L (extend r.1 p) ↔ test L (extend r.2 q) := by
  obtain ⟨j,k,hij,hik,hjk⟩ := (by decide : ∀ i : I, ∃ j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k) i
  let T := S.times b e r
  let m := depth n L
  let P := duo S.D T (a++u) (a++v)
  let d : Args := ⟨H.y,P j,P k⟩
  obtain ⟨Q,hQ,hR⟩ := S.corner (T:=T) (u:=a++u) (v:=a++v) hij hik hjk
    (H.cost.coeff d rfl) (Cost.vars d n).2.1 (Cost.vars d n).2.2
    H.fit₁.1 H.fit₂.1 hr hr'
  refine S.finish Q H.cost (by show n ≤ n+6;omega) le_rfl (congrArg Args.t hQ) ?_ hp hq hR hcong
  rw [hQ]
  have h1 := (H.fit₁.1.inv (SurfaceCore.reduced_tail hr)).1
  have h2 := (H.fit₂.1.inv (SurfaceCore.reduced_tail hr')).1
  refine ⟨H.lt₁,H.lt₂,h1 j,h1 k,h2 j,h2 k,?_⟩
  intro c1 c2 hs ht
  exact apart_le (pow_pos (h1 j) c1) (pow_pos (h1 k) c2)
    (pow_pos (h2 j) c1) (pow_pos (h2 k) c2) H.le₁ H.le₂
    (H.fit₁.compare H.fit₂ hu hv (2*m) a j k i c1 c2
      (gain m) hjk hij.symm hik.symm hs ht ha.ge le_rfl hr hr')

set_option maxHeartbeats 1000000 in
lemma alt_compare {i j : I} {q₁ q₂ : ℕ} (H : S.Scale b e r n J (tailDepth n L A B))
    (ha : a.length ≤ A) (hu : u.length ≤ B) (hij : i ≠ j)
    (hq₁ : altMin n L A B ≤ q₁) (hq₂ : altMin n L A B ≤ q₂)
    (hr₁ : Reduced (tailWord a i j q₁ u)) (hr₂ : Reduced (tailWord a i j q₂ u))
    (hp : S.link (S.T b e r.1) e (tailWord a i j q₁ u) p)
    (hq : S.link (S.T b e r.2) e (tailWord a i j q₂ u) q)
    (hcong : ∀ j, extend r.1 p j ≡ extend r.2 q j [ZMOD modulus L]) :
    test L (extend r.1 p) ↔ test L (extend r.2 q) := by
  obtain ⟨k,hik,hjk⟩ := (by decide : ∀ i j : I, i ≠ j → ∃ k : I, i ≠ k ∧ j ≠ k) i j hij
  let n' := n + 5*B
  let N := n' + 6 + 13*A
  let m := tailDepth n L A B
  have he : altMin n L A B = gain m + 3 := rfl
  let s (q : ℕ) := j :: (alt i j (q-1) ++ u)
  have hw {q : ℕ} (h : altMin n L A B ≤ q) :
      tailWord a i j q u = a ++ (i::s q) := by
    cases q with
    | zero => omega
    | succ q => simp [tailWord,s,alt]
  rw [hw hq₁] at hr₁ hp
  rw [hw hq₂] at hr₂ hq
  have hu₁ := tail_red hr₁
  have hu₂ := tail_red hr₂
  let T := S.times b e r
  let x : Z := duo S.D T (s q₁) (s q₂) j
  let d : Args := ⟨H.y,x,(x.1^(2*m+2),x.2^(2*m+2))⟩
  have h₁ : H.y.1^(m+1) ≤ H.u.1^(gain m+1) :=
    H.le₁.trans (pow_le_pow_right₀ (by have := H.fit₁.2.1;omega) (Nat.le_succ _))
  have h₂ : H.y.2^(m+1) ≤ H.u.2^(gain m+1) :=
    H.le₂.trans (pow_le_pow_right₀ (by have := H.fit₂.2.1;omega) (Nat.le_succ _))
  have ho : d.Ok m :=
    two_var_ok H.lt₁ H.lt₂
      (h₁.trans_lt (alt_big H.fit₁ (by omega : gain m+2 ≤ q₁) (SurfaceCore.reduced_tail hu₁)))
      (h₂.trans_lt (alt_big H.fit₂ (by omega : gain m+2 ≤ q₂) (SurfaceCore.reduced_tail hu₂)))
  have hc (P) (hP : P ∈ S.polys) : Cost d n' (pe T P) :=
    (H.cost.coeff d rfl P hP).mono (Nat.le_add_right _ _)
  have hy : Cost d n' (duo S.D T (s q₁) (s q₂) k) := by
    have hfix (F : E) (q : ℕ) : F.v (s q) k = F.v u k := by
      rw [show s q = j :: (alt i j (q-1) ++ u) from rfl,E.other _ _ hjk.symm,
        alt_fixes _ hik.symm hjk.symm]
    rw [show duo S.D T (s q₁) (s q₂) k = duo S.D T u u k from
      Prod.ext (hfix (env S.D T.1) q₁) (hfix (env S.D T.2) q₂)]
    exact (S.orbit_cost H.cost d rfl u k).mono (by unfold n';omega)
  obtain ⟨Q,hQ,hR⟩ := S.corner hij hik hjk hc (Cost.vars d n').2.1 hy H.fit₁.1 H.fit₂.1 hu₁ hu₂
  have htw (j) : Rep Q N (duo S.D T (a++(i::s q₁)) (a++(i::s q₂)) j) := by
    apply (S.orbit_rep Q (n:=n'+6) ?_ le_rfl a _ _ hR j).mono (by unfold N;omega)
    intro P hP
    rw [hQ]
    exact (hc P hP).mono (by omega)
  exact S.finish Q (m:=N) H.cost (by unfold N n';omega) (by unfold N;omega)
    (congrArg Args.t hQ) (by rw [hQ];exact ho) hp hq htw hcong

end Sys

end
end SFD
