import Conjectures.TriangleLogSaving.Nx05.NxLow
import Conjectures.TriangleLogSaving.Nx05.NxPeel
namespace NXF
open Finset

variable {c : ℝ} {w v : ℕ → ℝ}
def GridOk := ∀ ⦃i j⦄, i ∈ I → j ∈ I → i < j → test i j
def CoeffOk (z : ℕ → ℤ) := ∀ x : Fin 171, (∑ i ∈ I, if x.val ∈ L i then -(z i) else z i) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma twoStrict (b : box c w) (b' : box c v) (a : same w v)
    (grid : GridOk) (u : CoeffOk U) (v' : CoeffOk V)
    (ct : (flip w v).card = 2) : 160 < c := by
  obtain ⟨i,T,e,t,o⟩ := peel (k:=1) ct
  obtain ⟨j,rfl⟩ := card_eq_one.mp t
  have ij := o j (mem_singleton_self j)
  have f : i ∈ flip w v := by rw [e];simp
  have g : j ∈ flip w v := by rw [e];simp
  have eq (z : ℕ → ℤ) (hz : CoeffOk z) := relDiff z hz w v
  have hu := eq U u
  have hv := eq V v'
  rw [e,sum_insert (by simp [ij.ne]),sum_singleton] at hu hv
  exact low2 b b' a f g (grid (mem_filter.mp f).1 (mem_filter.mp g).1 ij) hu hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma threeStrict (b : box c w) (b' : box c v) (a : same w v)
    (grid : GridOk) (u : CoeffOk U)
    (ct : (flip w v).card = 3) : (125:ℝ)/4 < c := by
  by_contra! bad
  obtain ⟨i,T,e,t,o⟩ := peel (k:=2) ct
  obtain ⟨j,S,ee,tt,oo⟩ := peel (k:=1) t
  obtain ⟨k,rfl⟩ := card_eq_one.mp tt
  rw [ee] at o e
  have ij := o j (mem_insert_self _ _)
  have jk := oo k (mem_singleton_self k)
  have ik := ij.trans jk
  have f : i ∈ flip w v := by rw [e];simp
  have g : j ∈ flip w v := by rw [e];simp
  have h : k ∈ flip w v := by rw [e];simp
  have s {p q : ℕ} (p' : p ∈ flip w v) (q' : q ∈ flip w v) (pq : p < q) :=
    rareForced b b' a p' q' (grid (mem_filter.mp p').1 (mem_filter.mp q').1 pq) bad
  obtain ⟨rfl,rfl,rfl⟩ := triRare ij jk (s f g ij) (s f h ik) (s g h jk)
  obtain ⟨sz,ov,u5,u12,u24⟩ := fixedTri
  have dz : diff w v 12 + diff w v 24 = 0 :=
    (edge (subR (mem_filter.mp g).1) (subR (mem_filter.mp h).1) b b' a g h).2.1 (by
      rw [sz,ov];push_cast;linarith only [bad])
  have hu := relDiff U u w v
  rw [e,sum_insert (by decide),sum_insert (by decide),sum_singleton,u5,u12,u24] at hu
  push_cast at hu
  apply neqD f
  linarith only [dz,hu]
end NXF
