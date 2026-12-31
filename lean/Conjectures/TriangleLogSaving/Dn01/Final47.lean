import Conjectures.TriangleLogSaving.Dn01.Front
import Conjectures.TriangleLogSaving.Dn01.Holes
import Conjectures.TriangleLogSaving.Dn01.Pack
import Conjectures.TriangleLogSaving.Dn01.Case0
import Conjectures.TriangleLogSaving.Dn01.Case1
import Conjectures.TriangleLogSaving.Dn01.Case2
import Conjectures.TriangleLogSaving.Dn01.Case3
import Conjectures.TriangleLogSaving.Dn01.Case4

open Pack47 in
lemma no47 (v w : ℕ → ℕ) (hv : (∑ x ∈ Finset.range 47, v x)=49)
    (hw : (∑ x ∈ Finset.range 47, w x)=49) (h0 : v 0 = 7)
    (h1 : ∀ x ∈ Finset.range 47, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range 47, w x ≤ 2)
    (hc : ∀ h ∈ Finset.range 47, ∑ x ∈ Finset.range 47, v x * v ((x+h) % 47) =
      ∑ x ∈ Finset.range 47, w x * w ((x+h) % 47)) : False := by
  obtain ⟨a,b,ha,hb,hab,hB⟩ := lo47 v w hv hw h0 h1 h2 hc
  obtain ⟨u,z,hu,hz,hu0,hu1,hz2,hc',hw'⟩ := norm161 v w hv hw h0 h1 h2 hc a b ha hb hab
  have e : ((Finset.range 47).filter fun x => z x = 1) =
      ((Finset.range 47).filter fun x => w ((a+(b+47-a)*x) % 47) = 1) := by
    exact Finset.filter_congr fun i hi => by rw [hw' i hi]
  rw [← e] at hB
  have hh := holes161 u z hu hz hu0 hu1 hz2 hc' _ rfl hB
  have ht := corr47 u z hu0 hu1 hc'
  generalize he : ((Finset.range 47).filter fun x => z x = 1) = B at hB hh
  change B ∈ ({B0,B1,B2,B3,B4} : Finset (Finset ℕ)) at hB
  simp only [Finset.mem_insert,Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact noRows z B0 _ R0 M0 F0 hz2 he hh ht cov0 all0 valid0 free0
  · exact noRows z B1 _ R1 M1 F1 hz2 he hh ht cov1 all1 valid1 free1
  · exact noRows z B2 _ R2 M2 F2 hz2 he hh ht cov2 all2 valid2 free2
  · exact noRows z B3 _ R3 M3 F3 hz2 he hh ht cov3 all3 valid3 free3
  · exact noRows z B4 _ R4 M4 F4 hz2 he hh ht cov4 all4 valid4 free4
