import Conjectures.TriangleLogSaving.Ol04.Levels
namespace OL.Verify
open Finset
open scoped Classical

private theorem symmetric (u : Finset ℕ) (a b : ℕ) : sep u a b ↔ sep u b a := by
  unfold sep
  tauto

private theorem orient {x y : ℕ} {J es : List ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hf : fits f p) (hx : x ∈ D) (_hy : y ∈ D)
    (hn : J.Nodup) (hi : ∀ i ∈ J, i ∈ I)
    (hs : ∀ i ∈ J, sep (row f i) x y)
    (h3 : level 2 (J.map (force p x)) ||| (2^x ||| 2^y) = domain)
    (h4 : level (J.length / 2) (J.map (possible p)) &&&
      (domain ^^^ ((2^x ||| 2^y) ||| unionWords (es.map fun u => 2^u))) = 0)
    (ha : ∀ u ∈ es, level 2 (J.map (avoid p u)) ||| (2^x ||| 2^y) = domain)
    (z : ℕ) (hz : z ∈ D) (hxz : x ≠ z) (hyz : y ≠ z) :
    2 ≤ (I.filter fun i => sep (row f i) x y ∧ sep (row f i) x z).card ∧
      ∀ t ∈ D, t ≠ x → t ≠ y → t ≠ z →
        2 ≤ (I.filter fun i => sep (row f i) x y ∧ ¬ sep (row f i) z t).card := by
  constructor
  · exact lower_count (force p x) hz J hn _
      (fun i h b => ⟨hi i h,hs i h,force_sep hf (hi i h) hx hz b⟩)
      (unmask hz hxz.symm hyz.symm h3)
  intro t ht htx hty _
  by_cases hze : z ∈ es
  · exact lower_count (avoid p z) ht J hn _
      (fun i h b => ⟨hi i h,hs i h,avoid_sep hf (hi i h) hz ht b⟩)
      (unmask ht htx hty (ha z hze))
  by_cases hte : t ∈ es
  · exact lower_count (avoid p t) hz J hn _
      (fun i h b => ⟨hi i h,hs i h,fun s => avoid_sep hf (hi i h) ht hz b ((symmetric _ _ _).mp s)⟩)
      (unmask hz hxz.symm hyz.symm (ha t hte))
  have h1 := small hf hz hxz.symm hyz.symm hze hi h4
  have h2 := small hf ht htx hty hte hi h4
  have hlen := avoid_length (row f) z t J
  let U := J.filter fun i => decide (z ∉ row f i ∧ t ∉ row f i)
  have hlo : 2 ≤ U.length := by dsimp only [U]; omega
  rw [← List.toFinset_card_of_nodup (hn.filter _)] at hlo
  apply hlo.trans
  apply card_le_card
  intro i h
  obtain ⟨hJ,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
  obtain ⟨a,b⟩ := of_decide_eq_true hb
  exact mem_filter.mpr ⟨hi i hJ,hs i hJ,fun e => a (e.mpr b)⟩

private theorem cert {x y : ℕ} {f : ℕ → ℕ} (hs : shape f)
    (hc : ∀ a ∈ D, ∃ w, checkRow a w = true) (hx : x ∈ D) (hy : y < x) :
    ∃ p J es, fits f p ∧ check p x y J es = true := by
  obtain ⟨w,hw⟩ := hc x hx
  have h := List.all_eq_true.mp hw y (List.mem_range.mpr hy)
  obtain ⟨h0,p,hp,hf⟩ := fitting hs
  unfold verify at h
  split at h
  · exact ⟨p,_,_,hf,List.all_eq_true.mp h p hp⟩
  · exact ⟨0,_,_,h0,h⟩

theorem sufficient (f : ℕ → ℕ) (hs : shape f) (hc : ∀ x ∈ D, ∃ w, checkRow x w = true) :
    passes I (row f) := by
  intro x hx y hy z hz hxy hxz hyz
  rcases lt_or_gt_of_ne hxy with h|h
  · obtain ⟨p,J,es,hf,hc'⟩ := cert hs hc hy h
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc'
    obtain ⟨⟨⟨⟨⟨⟨ho,_⟩,hsep⟩,_⟩,h3⟩,h4⟩,ha⟩ := hc'
    obtain ⟨hn,hi⟩ := ordered ho
    rw [Nat.or_comm (2^y) (2^x)] at h3 h4
    simp only [Nat.or_comm (2^y) (2^x)] at ha
    exact orient hf hx hy hn hi
      (fun i hJ => (symmetric _ _ _).mp (force_sep hf (hi i hJ) hy hx (hsep i hJ)))
      h3 h4 ha z hz hxz hyz
  · obtain ⟨p,J,es,hf,hc'⟩ := cert hs hc hx h
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc'
    obtain ⟨⟨⟨⟨⟨⟨ho,_⟩,hsep⟩,h3⟩,_⟩,h4⟩,ha⟩ := hc'
    obtain ⟨hn,hi⟩ := ordered ho
    exact orient hf hx hy hn hi
      (fun i hJ => force_sep hf (hi i hJ) hx hy (hsep i hJ)) h3 h4 ha z hz hxz hyz
end OL.Verify
