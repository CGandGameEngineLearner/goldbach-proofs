import Conjectures.TriangleLogSaving.Gf07.Move
import Conjectures.TriangleLogSaving.Gf07.Count
import Conjectures.TriangleLogSaving.Gf07.Scale

theorem Conjectures.TriangleLogSaving.Gf07 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
∀ p w : ℤ →₀ ℝ, p ≠ 0 → w ≠ 0 →
let prod := fun (h g : ℤ →₀ ℝ) (z : ℤ) => ∑ j ∈ g.support, g j * h (z-j)
let eqn := fun (X Y : ℤ →₀ ℝ) => ∀ z : ℤ, prod w X z = prod p Y z
(∀ X Y : ℤ →₀ ℝ, X ≠ 0 → eqn X Y → Real.sqrt L < X.support.card + (Y.support.card:ℝ)) →
let H := Real.sqrt (Real.sqrt L)
let starts := Pz.filter fun x => ∃ X Y : ℤ →₀ ℝ, X.support ⊆ Pz ∧ x ∈ X.support ∧
 (∀ u ∈ X.support, x ≤ u) ∧ eqn X Y ∧
 ((Y.support \ Ez).card:ℝ) * Real.log L ≤ c*H
(starts.card:ℝ) * Real.exp (c*H) ≤ n) := by
  -- Adapted from kamyururi's Gp03 with signed convolution and a roughness cutoff.
  classical
  obtain ⟨K,hK,N,hN⟩ := SiftGU.tupleSieve
  obtain ⟨c,hc,M,hM⟩ := SignedGF.estimate K hK
  refine ⟨c,hc,max N M,?_⟩
  intro n hn hn' _ L I A B U P Q _ _ hPQ _ s _ _ E Pz Ez p w hp _ prod eqn hbig H S
  obtain ⟨_,k,e,y,hk,hk',hy,hy',hylog,hex,hest⟩ :=
    hM n (le_trans (le_max_right _ _) hn) hn'
  have pick (x : ℤ) (hx : x ∈ S) :
      ∃ X Y : ℤ →₀ ℝ, X.support ⊆ Pz ∧ x ∈ X.support ∧
        (∀ b ∈ X.support, x ≤ b) ∧ eqn X Y ∧
        ((Y.support \ Ez).card:ℝ)*Real.log L ≤ c*H :=
    (Finset.mem_filter.mp hx).2
  choose! X Y hsub hX hl he hb using pick
  have hp' : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp
  have agree (a b : ℤ →₀ ℝ) (z : ℤ) : prod a b z = SignedGF.conv a b z := by
    unfold prod SignedGF.conv
    simp_rw [mul_comm (b _),mul_comm (a _)]
    conv_lhs => arg 2; ext i; rw [mul_comm]
    exact GpMove.flip (Finset.Subset.refl a.support) (Finset.Subset.refl b.support) _
  have same (a b : ℤ →₀ ℝ) : eqn a b ↔ ∀ z, SignedGF.conv w a z = SignedGF.conv p b z := by
    unfold eqn
    simp_rw [agree]
  have bound (U V : ℤ →₀ ℝ) (hu : U ≠ 0)
    (h : ∀ z, SignedGF.conv w U z = SignedGF.conv p V z) :
      2*k < U.support.card + V.support.card := by
    exact_mod_cast lt_of_le_of_lt hk' (hbig U V hu ((same U V).mpr h))
  let f := fun (x a : ℤ) => X x (x+a)
  let g := fun (x a : ℤ) => Y x (x+a)
  have hf (x : ℤ) (hx : x ∈ S) : f x 0 ≠ 0 := by
    simpa only [f, add_zero] using Finsupp.mem_support_iff.mp (hX x hx)
  obtain ⟨T,ht,hit⟩ := GpTree.cover k (by omega) S f g hf
    (SignedGF.step k S p w hp' X Y hX hl (fun x hx => (same _ _).mp (he x hx)) bound)
  have pin (b : ℕ) (mb : b ∈ P) : 2*b < n ∧ (n-b).Prime := by
    have hpB := Finset.mem_filter.mp (hPQ (Finset.mem_union_left Q mb))
    exact ⟨(Finset.mem_filter.mp hpB.1).2.2,hpB.2⟩
  have lm (C : Finset ℕ) (x : ℤ) : x ∈ C.image (fun i => (i:ℤ)) ↔ ∃ i ∈ C, (i:ℤ) = x := by
    simp
  have hs (x : ℤ) (hx : x ∈ S) : 0 ≤ x ∧ x ≤ n := by
    obtain ⟨b,hb',rfl⟩ := (lm P _).mp (Finset.mem_filter.mp hx).1
    have := (pin b hb').1
    omega
  refine le_trans (mul_le_mul_of_nonneg_right
    (SignedGF.count n k e y S T K hk hk' hy hy' hs ht ?_
      (hN n (le_trans (le_max_left _ _) hn)) hK) (Real.exp_pos _).le) hest
  intro x hx
  obtain ⟨D,hD,hd,hpos⟩ := hit x hx
  let Z := ((Y x).support \ Ez).image (fun b => b-x)
  have hZ : Z.card ≤ e := Finset.card_image_le.trans (hex _ (hb x hx))
  refine ⟨D,hD,hd,Z,hZ,?_⟩
  intro a ma good
  rcases hpos a ma with h | h
  · obtain ⟨b,mb,heq⟩ := (lm P _).mp (hsub x hx (Finsupp.mem_support_iff.mpr h))
    obtain ⟨hle,hpr⟩ := pin b mb
    refine ⟨b,heq.symm,hle,?_⟩
    rw [hpr.minFac_eq]
    omega
  · have hm : x+a ∈ Ez := by
      by_contra hnz
      exact good (Finset.mem_image.mpr ⟨x+a,
        Finset.mem_sdiff.mpr ⟨Finsupp.mem_support_iff.mpr h,hnz⟩,by omega⟩)
    obtain ⟨b,mb,heq⟩ := (lm E _).mp hm
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp mb).1
    refine ⟨b,heq.symm,(Finset.mem_filter.mp hi).2.2,?_⟩
    have hyl : Real.log y < Real.log (n-b).minFac := hylog.trans_lt hr
    by_contra! hle
    exact hyl.not_ge (Real.log_le_log (by exact_mod_cast Nat.minFac_pos (n-b)) (by exact_mod_cast hle))
