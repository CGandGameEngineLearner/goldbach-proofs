import Conjectures.TriangleLogSaving.Dc09.Extract

-- We orient the verified DC03 paths of pacholigoooo in both directions.
noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private def endsOf (v : ℕ → ℕ → ℕ) (K : ℕ) (z : ℕ × Bool) (i : ℕ) :=
  if z.2 then v z.1 (2*K+1-i) else v z.1 i

private def edgeIx (K : ℕ) (z : ℕ × Bool) (i : ℕ) :=
  if z.2 then 2*K-i else i

private theorem edgeMul (v : ℕ → ℕ → ℕ) (K : ℕ) (z : ℕ × Bool) {i : ℕ} (hi : i < 2*K+1) :
    endsOf v K z i * endsOf v K z (i+1) =
      v z.1 (edgeIx K z i) * v z.1 (edgeIx K z i + 1) := by
  unfold endsOf edgeIx
  split
  · rw [show 2*K+1-i = 2*K-i+1 by omega, show 2*K+1-(i+1) = 2*K-i by omega, mul_comm]
  · rfl

private theorem crossCount {v : ℕ → ℕ → ℕ} {t : ℕ}
    (hin : Set.InjOn (fun z : ℕ × ℕ => v z.1 z.2 * v z.1 (z.2+1))
      (↑(range t ×ˢ range (2*K+1))))
    (hf : ∀ j < t, ∀ i < 2*K+1, v j i * v j (i+1) ∈ fine N)
    (P : Finset (ℕ × ℕ))
    (h : ∀ z : ℕ × Bool, z.1 < t → ∃ i < 2*K+1,
      (endsOf v K z i, endsOf v K z (i+1)) ∈ P) : 2*t ≤ P.card := by
  let S := range t ×ˢ (univ : Finset Bool)
  have hs (z : ℕ × Bool) (hz : z ∈ S) := mem_range.mp (mem_product.mp hz).1
  choose! a ha hb using h
  let e := fun z => (endsOf v K z (a z), endsOf v K z (a z+1))
  have bound (z : ℕ × Bool) (hz : z ∈ S) : edgeIx K z (a z) < 2*K+1 := by
    have := ha z (hs z hz)
    unfold edgeIx
    split <;> omega
  have inj : Set.InjOn e S := by
    intro z hz w hw he
    have hmul := congrArg (fun q : ℕ × ℕ => q.1*q.2) he
    change endsOf v K z (a z) * endsOf v K z (a z+1) =
      endsOf v K w (a w) * endsOf v K w (a w+1) at hmul
    rw [edgeMul v K z (ha z (hs z hz)), edgeMul v K w (ha w (hs w hw))] at hmul
    have hmem (q : ℕ × Bool) (hq : q ∈ S) :
        (q.1,edgeIx K q (a q)) ∈ range t ×ˢ range (2*K+1) :=
      mem_product.mpr ⟨mem_range.mpr (hs q hq), mem_range.mpr (bound q hq)⟩
    have hpair := hin (hmem z hz) (hmem w hw) hmul
    obtain ⟨hfirst, hidx⟩ := Prod.mk.injEq _ _ _ _ |>.mp hpair
    refine Prod.ext hfirst ?_
    have hff := hf _ (hs z hz) _ (bound z hz)
    simp only [fine, mem_filter] at hff
    have hns := hff.2
    have hx := congrArg Prod.fst he
    have hor (q : ℕ × Bool) (hq : q ∈ S) :
        (e q).1 = if q.2 then v q.1 (edgeIx K q (a q)+1) else v q.1 (edgeIx K q (a q)) := by
      have := ha q (hs q hq)
      simp only [e, endsOf, edgeIx]
      split
      · rw [show 2*K+1-a q = 2*K-a q+1 by omega]
      · rfl
    rw [hor z hz, hor w hw, ← hfirst, ← hidx] at hx
    by_contra hne
    apply hns
    refine ⟨v z.1 (edgeIx K z (a z)), ?_⟩
    rw [sq]
    apply congrArg (v z.1 (edgeIx K z (a z)) * ·)
    cases hz' : z.2 <;> cases hw' : w.2 <;> simp_all only [Bool.false_eq_true,
      ite_false, ite_true, not_true_eq_false, Bool.true_eq_false]
  have hc : S.card ≤ P.card := card_le_card_of_injOn e (fun z hz => hb z (hs z hz)) inj
  simpa [S, Nat.mul_comm] using hc

private theorem firstHeight (g : Region K Z N D X V d δ u) {p q : ℕ}
    (hq : q.Prime) (h : p*q ∈ fine N) : height V d 1 q ≤ δ := by
  simp only [fine, mem_filter] at h
  have hh := h.1.2.2
  have hn : N < q^3 := hh.trans_le (Nat.pow_le_pow_left
    (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left q p)) _)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hqv : V * exp (-δ) ≤ (q:ℝ) := by
    by_contra! hlt
    have he := pow_le_pow_left₀ hq'.le hlt.le 3
    rw [g.cube] at he
    exact hn.not_ge (by exact_mod_cast he)
  have hv := g.vp
  simp only [height, Nat.reduceMod, Nat.reduceEqDiff, ite_false, Nat.reduceDiv, pow_zero, one_mul]
  apply (Real.log_le_iff_le_exp (by positivity : 0 < V/q)).mpr
  rw [div_le_iff₀ hq', mul_comm (exp δ)]
  rw [exp_neg, ← div_eq_mul_inv] at hqv
  exact (div_le_iff₀ (exp_pos δ)).mp hqv

private theorem crossing (a b : ℕ → ℝ) (n : ℕ) (h0 : b 0 ≤ a 0) (hn : a n < b n) :
    ∃ i < n, b i ≤ a i ∧ a (i+1) < b (i+1) := by
  have hex : ∃ j, a j < b j := ⟨n, hn⟩
  have hh := Nat.find_spec hex
  have hle := Nat.find_min' hex hn
  generalize he : Nat.find hex = j at hh hle
  cases j with
  | zero => exact (hh.not_ge h0).elim
  | succ i =>
    exact ⟨i, by omega, le_of_not_gt (Nat.find_min hex (show i < Nat.find hex by omega)), hh⟩

theorem cross (g : Region K Z N D X V d δ u) {t : ℕ} (ht : hit N K D t)
    (b : ℕ → ℝ) (b0 : b 0 = 0) (bn : b (2*K+1) = H) :
    2*t ≤ (sector Z N V d 0 0 δ).card ∧
    2*t ≤ ∑ i ∈ range (2*K+1), (sector Z N V d i (b i) (b (i+1)-b i)).card := by
  obtain ⟨v,hv,hin⟩ := extractDC g ht
  have hf (j : ℕ) (hj : j < t) (i : ℕ) (hi : i < 2*K+1) :=
    ((hv j hj).2.2.2 i hi).2
  let w := endsOf v K
  have vert (z : ℕ × Bool) (hz : z.1 < t) (i : ℕ) (hi : i ≤ 2*K+1) :
      (w z i).Prime ∧ w z i ≤ Z := by
    unfold w endsOf
    split <;> exact (hv z.1 hz).2.2.1 _ (by omega)
  have init (p : ℕ) (hp : D < p) : 0 < height V d 0 p := by
    have hd : 0 < d := by linarith [g.wide, g.gap]
    simp only [height, Nat.zero_mod, ite_true, Nat.zero_div, pow_zero, one_mul]
    exact log_pos ((one_lt_div hd).mpr (g.low.trans_lt (by exact_mod_cast hp)))
  have hstart (z : ℕ × Bool) (hz : z.1 < t) : 0 < height V d 0 (w z 0) := by
    apply init
    simp only [w, endsOf, Nat.sub_zero]
    split
    · exact (hv z.1 hz).2.1
    · exact (hv z.1 hz).1
  have hlast (z : ℕ × Bool) (hz : z.1 < t) : height V d (2*K+1) (w z (2*K+1)) < H := by
    have hh : D < w z (2*K+1) := by
      simp only [w, endsOf, Nat.sub_self]
      split
      · exact (hv z.1 hz).1
      · exact (hv z.1 hz).2.1
    have he := echoH g.toSite (Nat.zero_le (2*K+1)) (vert z hz _ le_rfl).1.pos
    rw [Nat.sub_zero] at he
    linarith [init _ hh]
  have he (z : ℕ × Bool) (hz : z.1 < t) (i : ℕ) (hi : i < 2*K+1) :
      w z i * w z (i+1) ∈ fine N := by
    unfold w
    rw [edgeMul v K z hi]
    exact hf _ hz _ (by unfold edgeIx; split <;> omega)
  have sec (z : ℕ × Bool) (hz : z.1 < t) (i : ℕ) (hi : i < 2*K+1)
      (s a : ℝ) (hl : s ≤ height V d i (w z i)) (hr : height V d (i+1) (w z (i+1)) ≤ s+a) :
      (w z i, w z (i+1)) ∈ sector Z N V d i s a := by
    obtain ⟨hp,hp'⟩ := vert z hz i hi.le
    obtain ⟨hq,hq'⟩ := vert z hz (i+1) hi
    have hm := he z hz i hi
    simp only [fine, mem_filter] at hm
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,hp'⟩,
      mem_Icc.mpr ⟨hq.pos,hq'⟩⟩,hp,hq,hm.1.2.1,hl,?_,hr⟩
    simp only [w, endsOf]
    split
    · have hm := ((hv _ hz).2.2.2 (2*K-i) (by omega)).1
      have h₁ := echoH g.toSite hi.le (vert z hz i hi.le).1.pos
      have h₂ := echoH g.toSite (show i+1 ≤ 2*K+1 from hi) (vert z hz (i+1) hi).1.pos
      simp only [w, endsOf, *, ite_true] at h₁ h₂
      rw [show 2*K+1-i = 2*K-i+1 by omega] at h₁ ⊢
      rw [show 2*K+1-(i+1) = 2*K-i by omega] at h₂ ⊢
      linarith only [h₁,h₂,hm]
    · exact ((hv _ hz).2.2.2 i hi).1
  constructor
  · apply crossCount hin hf
    intro z hz
    refine ⟨0, by omega, sec z hz 0 (by omega) 0 δ (hstart z hz).le ?_⟩
    rw [zero_add δ]
    exact firstHeight g (vert z hz 1 (by omega)).1 (he z hz 0 (by omega))
  · refine le_trans (crossCount hin hf _ ?_) card_biUnion_le
    intro z hz
    obtain ⟨i,hi,ha,hb⟩ := crossing (fun i => height V d i (w z i)) b (2*K+1)
      (b0.trans_le (hstart z hz).le) ((hlast z hz).trans_eq bn.symm)
    refine ⟨i,hi,mem_biUnion.mpr ⟨i,mem_range.mpr hi,sec z hz i hi _ _ ha ?_⟩⟩
    rw [add_sub_cancel]
    exact hb.le

end Dike
