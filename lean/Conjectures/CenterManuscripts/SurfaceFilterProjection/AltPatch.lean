import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AltData

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)
open SFD.Alt
variable {K D : Type*} [Field K] [CharZero K] [CommRing D] [Algebra ℚ D] [Algebra K D]

variable [IsDomain D]
lemma transport (t n x y : D) (e : K) (u v : K[X][X]) (j : ℕ) (hj : j ≤ S.G.k)
    (i : Fin S.G.n) (hi : Irreducible (baseP K (S.G.fZ i)))
    (hr : Reflects (C t) (baseP K (S.G.fZ i)))
    (hu : Shape (baseP K (S.G.fZ i)) j u) (hv : Shape (baseP K (S.G.fZ i)) j v)
    (hl : ¬ (baseP K (S.G.fZ i))^(j+1) ∣ v.coeff 1)
    (hx : SFD.Alt.val t n u = atP t S.G.F ^ S.G.k * x)
    (hy : SFD.Alt.val t n v = atP t S.G.F ^ (S.G.k+1) * y)
    (hp : atP t (S.G.fZ i) ∣ S.check P (atP t) i (algebraMap K D e) x y) :
    ∃ a : D[X], a.eval t = n ∧ ∀ m : D[X], baseP D (S.G.fZ i)^(S.G.k+2) ∣ m-a →
      baseP D (S.G.fZ i)^S.G.k ∣ SFD.Alt.val X m u ∧ baseP D (S.G.fZ i)^(S.G.k+1) ∣ SFD.Alt.val X m v ∧
      ∀ x' y', SFD.Alt.val X m u = baseP D S.G.F^S.G.k*x' → SFD.Alt.val X m v = baseP D S.G.F^(S.G.k+1)*y' →
        baseP D (S.G.fZ i) ∣ S.check P (baseP D) i (C (algebraMap K D e)) x' y' := by
  let f := fun i => baseP K (S.G.fZ i)
  let g := ∏ j ∈ Finset.univ.erase i, f j
  have he : baseP K S.G.F = f i * g := by rw [S.Fprod]; exact (Finset.mul_prod_erase _ _ (mem_univ i)).symm
  have hc : IsCoprime (f i) g := IsCoprime.prod_right
    (fun l hl => S.cop K i l (Finset.ne_of_mem_erase hl).symm)
  rw [← baseAt K t S.G.F] at hx hy
  rw [← baseAt K t (S.G.fZ i),← S.evalTestK P i e] at hp
  have := transport_at hi hj hr hu hv hl he (hi.coprime_iff_not_dvd.mp hc) hx hy hp
  simp only [baseX,S.evalXK] at this
  exact this

theorem alternate (t n : D) (e : K) (a p : I → D)
    (hn : atP t S.G.F ≠ 0) (hs : S.state (atP t) a) (h : S.link P (atP t) (algebraMap K D e) a p)
    (b : I → K[X][X]) (j : ℕ) (hj : j ≤ S.G.k)
    (hb : ∀ i, atP t S.G.F^S.G.m ∣ SFD.Alt.val t n (b i) - a i)
    (hc : ∀ i, Irreducible (baseP K (S.G.fZ i)) ∧ Reflects (C t) (baseP K (S.G.fZ i)) ∧
      Shape (baseP K (S.G.fZ i)) j (b 0) ∧
      Shape (baseP K (S.G.fZ i)) j (b 1 - C (baseP K S.L)*b 0) ∧
      ¬ (baseP K (S.G.fZ i))^(j+1) ∣ (b 1 - C (baseP K S.L)*b 0).coeff 1) :
    ∃ m x y : D[X], m.eval t = n ∧ S.app (atP t) a (x.eval t) (y.eval t) ∧
      S.approxPoly (fun i => SFD.Alt.val X m (b i)) x y ∧
      baseP D S.G.H ∣ S.remQ P (baseP D) (C (algebraMap K D e)) x y := by
  obtain ⟨u,v,hu,hv,happ,hq⟩ := S.pre P t _ a p _ hs h hb
  let L := b 1 - C (baseP K S.L)*b 0
  have hl : SFD.Alt.val t n L = atP t S.G.F ^ (S.G.k+1)*v := by
    simpa only [L,SFD.Alt.val,eval₂_sub,eval₂_mul,eval₂_C,AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe,baseAt] using hv
  have ht (i : Fin S.G.n) := S.transport P t n u v e (b 0) L j hj i
    (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2.1 (hc i).2.2.2.2 hu hl
    ((S.places P _ hn _ u v).mp hq i)
  choose r hr ht' using ht
  obtain ⟨m,hm,hg⟩ := S.patchPow t n (S.G.k+2) r hr
  have ha (i) := ht' i m (hg i)
  obtain ⟨x,hx⟩ := S.Fpow S.G.k (SFD.Alt.val X m (b 0)) (fun i => (ha i).1)
  obtain ⟨y,hy⟩ := S.Fpow (S.G.k+1) (SFD.Alt.val X m L) (fun i => (ha i).2.1)
  have hh := congrArg (Polynomial.eval t) hx
  have hh' := congrArg (Polynomial.eval t) hy
  rw [evalVal,hm,hu,eval_mul,eval_pow] at hh
  rw [evalVal,hm,hl,eval_mul,eval_pow] at hh'
  have ex : u = x.eval t := mul_left_cancel₀ (pow_ne_zero _ hn) hh
  have ey : v = y.eval t := mul_left_cancel₀ (pow_ne_zero _ hn) hh'
  refine ⟨m,x,y,hm,by rwa [← ex,← ey],?_,?_⟩
  · have hy' : SFD.Alt.val X m (b 1) - baseP D S.L * SFD.Alt.val X m (b 0) = baseP D S.G.F^(S.G.k+1) * y := by
      simpa only [L,SFD.Alt.val,eval₂_sub,eval₂_mul,eval₂_C,AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,baseX] using hy
    unfold approxPoly app
    constructor
    · simp only [hx,sub_self,dvd_zero]
    · rw [hy',sub_self];exact dvd_zero _
  · exact (S.places P _ (S.nzF hn) _ x y).mpr (fun i => (ha i).2.2 x y hx hy)

end Chart

end
end SFP
