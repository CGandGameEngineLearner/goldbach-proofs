import Conjectures.TriangleLogSaving.Da09.Series
import Conjectures.TriangleLogSaving.Da09.Scale
import Conjectures.TriangleLogSaving.Da09.Ratio
import Conjectures.TriangleLogSaving.Da09.Flow
import Conjectures.TriangleLogSaving.Da09.Exchange

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

theorem run {Y N K H : ℕ} {h : ℝ}
    (hk : 1 ≤ K) (hy : 1024 ≤ Y) (hY : 100000000 ≤ Y) (hn : Y ≤ N) (hu : 4*N ≤ 5*Y)
    (he : Even N) (hh : 0 < h) (hs : h*K ≤ 1/100000)
    (hm : (8:ℝ)^K*(1+10000*h) ≤ N) (ht : 1 ≤ h^4 * Y)
    (hf : Fit Y N H) (hl : 100 ≤ log Y) (hL : (K:ℝ) ≤ log Y)
    (ha : 24*(log Y)^2 ≤ h^2*(log Y)^H)
    (hp : ∀ U : ℝ, 100 ≤ U → (Y:ℝ) ≤ U^4 → (1+h)*U ≤ Y → h/2 ≤ freq Y h U Set.univ)
    (k : ℕ) (hb : (k:ℝ)*128*(log Y)^3 ≤ sg N*h^2*Y) (hg : k ≤ (gold N).card) :
    ∃ D : ℕ, 2*D < N/2 ∧ 2^(K-1)*(N/2) ≤ D^2 ∧ D^2 < 2^K*(N/2) ∧
    ∃ S T : Finset ℕ, S ⊆ fine N ∧ T ⊆ fine N ∧ Disjoint S T ∧
      (∀ d ∈ Finset.Icc 1 D, (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card) ∧
      S.card = (K+1)*k ∧ T.card = (K+1)*k ∧ (S.filter Nat.Prime).card = k ∧ (T.filter Nat.Prime).card = 0 := by
  obtain ⟨V,d,D,hv,hd,hdl,hdr,hp1,hp2,hp3,hp4,hD,hD',h2⟩ := scale hk hy hn hu he hh hs hm hY ht
  obtain ⟨P,g⟩ := geom hk hy hn hu he hh hs hv hd hdl hdr hp1 hp2 hp3 hp4 hD hD' h2
  obtain ⟨hs1,hs2,hs3,_⟩ := g.sizes 0 (by omega)
  obtain ⟨R,hr,hdiff⟩ := layers (2*K) (net Y N h P) k
    (funds g hf hl hL ha (hp _ hs1 hs2 hs3) k hb)
  exact ⟨D,h2,hD,hD',exchange g k hg R hr hdiff⟩
end Lad
