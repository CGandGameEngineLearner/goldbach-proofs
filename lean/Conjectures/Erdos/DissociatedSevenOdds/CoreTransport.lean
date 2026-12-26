import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreInsert

/-! Transport of finite target sets and exceptions through an affine normalization. -/

namespace SevenOdd

open Finset

variable {S P R L M H : ZS} {a b m t w h y : ℤ} {n : ℕ} {K : ZS → ZS}

theorem affine_subset_iff (hm : m ≠ 0) :
    affine a m R ⊆ affine a m S ↔ R ⊆ S := by
  refine ⟨?_, affine_mono⟩
  intro h z hz
  exact (mem_affine_iff hm).mp (h (mem_affine_of_mem a m hz))

/-- An attainable value has an integral preimage, given by ordinary integer division. -/
theorem div_mem_of_mem_affine (hm : m ≠ 0) (hy : y ∈ affine a m S) :
    (y-a)/m ∈ S := by
  obtain ⟨z, hz, rfl⟩ := mem_affine.mp hy
  simpa only [add_sub_cancel_left, Int.mul_ediv_cancel_left _ hm] using hz

theorem mem_affine_div_iff (hm : m ≠ 0) :
    y ∈ affine a m S ↔ m ∣ y-a ∧ (y-a)/m ∈ S := by
  refine ⟨fun hy => ⟨affine_residue _ _ _ _ hy, div_mem_of_mem_affine hm hy⟩, ?_⟩
  rintro ⟨hd, hz⟩
  exact mem_affine.mpr ⟨_, hz, by rw [Int.mul_ediv_cancel' hd]; ring⟩

theorem affine_div_eq (hm : m ≠ 0) (he : a + m*t = y) :
    t = (y-a)/m := by
  rw [← he, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hm]

/-- A preimage of a weak selection has the same size and remains balanced-free. -/
theorem exists_preimage_BF (hm : m ≠ 0) (hp : P ⊆ affine a m S)
    (hc : P.card = n) (hb : BF P) :
    ∃ Q ⊆ S, Q.card = n ∧ BF Q ∧ affine a m Q = P := by
  obtain ⟨Q, hQ, rfl⟩ := subset_affine_iff.mp hp
  exact ⟨Q, hQ, (card_affine hm).symm.trans hc, (affine_BF hm).mp hb, rfl⟩

/-- A set of common targets changes by the same affine rule as each target set. -/
theorem common_affine_iff (hm : m ≠ 0)
    (hK : ∀ Q, K (affine a m Q) = affine b m (K Q)) :
    Common n K (affine a m S) (affine b m L) ↔ Common n K S L := by
  constructor
  · intro h Q hQ hc hb
    have hi := h _ (affine_mono hQ) ((card_affine hm).trans hc) ((affine_BF hm).mpr hb)
    rwa [hK, affine_subset_iff hm] at hi
  · intro h P hp hc hb
    obtain ⟨Q, hQ, hc', hb', rfl⟩ := exists_preimage_BF hm hp hc hb
    rw [hK]
    exact affine_mono (h _ hQ hc' hb')

/-- One balanced-free selection witnesses integrality of every common target. -/
theorem Common.transport (hl : Common n K S L) (he : S = affine a m R) (hm : m ≠ 0)
    (hK : ∀ Q, K (affine a m Q) = affine b m (K Q))
    (hex : ∃ P ⊆ S, P.card = n ∧ BF P) :
    ∃ M : ZS, L = affine b m M ∧ M.card = L.card ∧ Common n K R M := by
  subst S
  obtain ⟨P, hp, hc, hb⟩ := hex
  have hsub := hl P hp hc hb
  obtain ⟨Q, _, rfl⟩ := subset_affine_iff.mp hp
  rw [hK] at hsub
  obtain ⟨M, _, rfl⟩ := subset_affine_iff.mp hsub
  exact ⟨M, rfl, (card_affine hm).symm, (common_affine_iff hm hK).mp hl⟩

theorem Common.normalize_T (hl : Common n T S L) (s : Split S)
    (hex : ∃ P ⊆ S, P.card = n ∧ BF P) :
    ∃ M : ZS, L = affine (3*s.a) s.m M ∧ M.card = L.card ∧ Common n T (s.U ∪ s.E) M :=
  hl.transport s.eq s.pos.ne' (fun _ => affine_T s.pos.ne') hex

theorem Common.normalize_W (hl : Common n W S L) (s : Split S)
    (hex : ∃ P ⊆ S, P.card = n ∧ BF P) :
    ∃ M : ZS, L = affine (2*s.a) s.m M ∧ M.card = L.card ∧ Common n W (s.U ∪ s.E) M :=
  hl.transport s.eq s.pos.ne' (fun _ => affine_W s.pos.ne') hex

theorem Common.normalize_sums (k : ℕ) (hl : Common n (sums k) S L) (s : Split S)
    (hex : ∃ P ⊆ S, P.card = n ∧ BF P) :
    ∃ M : ZS, L = affine ((k : ℤ)*s.a) s.m M ∧ M.card = L.card ∧
      Common n (sums k) (s.U ∪ s.E) M :=
  hl.transport s.eq s.pos.ne' (fun _ => affine_sums s.pos.ne' k) hex

/-- The mixed alternative is invariant if both kinds of targets are transformed. -/
theorem mixed_affine_iff (hm : m ≠ 0) :
    Mixed (affine a m S) (3*a+m*t) (affine (4*a) m H) ↔ Mixed S t H := by
  constructor
  · intro h Q hQ hc hb
    have hi := h _ (affine_mono hQ) ((card_affine hm).trans hc) ((affine_BF hm).mpr hb)
    rwa [affine_T hm, mem_affine_iff hm, affine_V hm, affine_subset_iff hm] at hi
  · intro h P hp hc hb
    obtain ⟨Q, hQ, hc', hb', rfl⟩ := exists_preimage_BF hm hp hc hb
    rw [affine_T hm, mem_affine_iff hm, affine_V hm, affine_subset_iff hm]
    exact h _ hQ hc' hb'

/-- If a four-sum target has no integral preimage, the first alternative holds for
every weak five. In that case the original list can stand for any list of its size. -/
theorem Mixed.pull (h : Mixed (affine a m S) (3*a+m*t) H) (hm : m ≠ 0) :
    ∃ M : ZS, M.card = H.card ∧ Mixed S t M := by
  by_cases hr : residue H (4*a) m
  · obtain ⟨M, rfl⟩ := hr.exists_affine
    exact ⟨M, (card_affine hm).symm, (mixed_affine_iff hm).mp h⟩
  · refine ⟨H, rfl, ?_⟩
    intro Q hQ hc hb
    have hi := h _ (affine_mono hQ) ((card_affine hm).trans hc) ((affine_BF hm).mpr hb)
    rw [affine_T hm, mem_affine_iff hm, affine_V hm] at hi
    exact Or.inl (hi.resolve_right fun hh => hr ((affine_residue _ _ _).mono hh))

/-- Avoiding just one four-sum from H witnesses integrality of the T-target. -/
theorem Mixed.transport (h : Mixed S t H) (he : S = affine a m R) (hm : m ≠ 0)
    (hex : ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ ¬ H ⊆ V P) :
    ∃ u : ℤ, ∃ M : ZS, t = 3*a+m*u ∧ M.card = H.card ∧ Mixed R u M := by
  subst S
  obtain ⟨P, hp, hc, hb, hn⟩ := hex
  have hi := (h P hp hc hb).resolve_right hn
  obtain ⟨Q, _, rfl⟩ := subset_affine_iff.mp hp
  rw [affine_T hm] at hi
  obtain ⟨u, _, rfl⟩ := mem_affine.mp hi
  obtain ⟨M, hc', hh⟩ := h.pull hm
  exact ⟨u, M, rfl, hc', hh⟩

theorem Mixed.normalize (h : Mixed S t H) (s : Split S)
    (hex : ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ ¬ H ⊆ V P) :
    ∃ u : ℤ, ∃ M : ZS, t = 3*s.a+s.m*u ∧ M.card = H.card ∧
      Mixed (s.U ∪ s.E) u M :=
  h.transport s.eq s.pos.ne' hex

theorem Mixed.avoid_witness (hH : H.Nonempty)
    (hV : ∀ v : ℤ, ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ v ∉ V P) :
    ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ ¬ H ⊆ V P := by
  obtain ⟨v, hv⟩ := hH
  obtain ⟨P, hp, hc, hb, hn⟩ := hV v
  exact ⟨P, hp, hc, hb, fun hs => hn (hs hv)⟩

/-- Normalize a whole family. The list of four-sum exceptions may depend on the target. -/
theorem normalize_mixed_targets (s : Split S) (hn : 0 < n)
    (hV : ∀ v : ℤ, ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ v ∉ V P)
    (hl : ∀ t ∈ L, ∃ H : ZS, H.card = n ∧ Mixed S t H) :
    ∃ M : ZS, L = affine (3*s.a) s.m M ∧ M.card = L.card ∧
      ∀ t ∈ M, ∃ H : ZS, H.card = n ∧ Mixed (s.U ∪ s.E) t H := by
  have hr : residue L (3*s.a) s.m := by
    intro t ht
    obtain ⟨H, hc, h⟩ := hl t ht
    obtain ⟨u, _, he, _⟩ := h.normalize s
      (Mixed.avoid_witness (card_pos.mp (hc.symm ▸ hn)) hV)
    exact ⟨u, by rw [he, add_sub_cancel_left]⟩
  obtain ⟨M, heq⟩ := hr.exists_affine
  refine ⟨M, heq, by rw [heq, card_affine s.pos.ne'], ?_⟩
  intro u hu
  obtain ⟨H, hc, h⟩ := hl _ (heq.symm ▸ mem_affine_of_mem (3*s.a) s.m hu)
  have hh : Mixed (affine s.a s.m (s.U ∪ s.E)) (3*s.a+s.m*u) H := by
    intro P hp
    exact h P (hp.trans s.eq.symm.subset)
  obtain ⟨R, hR, hr'⟩ := hh.pull s.pos.ne'
  exact ⟨R, hR.trans hc, hr'⟩

/-- Badness means that any two weak fours missing the target have equal total. -/
theorem exists_bad_iff :
    (∃ h : ℤ, Bad S w h) ↔
      ∀ P ⊆ S, P.card = 4 → BF P → w ∉ W P →
      ∀ Q ⊆ S, Q.card = 4 → BF Q → w ∉ W Q → P.sum id = Q.sum id := by
  constructor
  · rintro ⟨h, hh⟩ P hp hc hb hw Q hq hc' hb' hw'
    exact ((hh _ hp hc hb).resolve_left hw).trans
      ((hh _ hq hc' hb').resolve_left hw').symm
  · intro he
    by_cases h : ∃ Q ⊆ S, Q.card = 4 ∧ BF Q ∧ w ∉ W Q
    · obtain ⟨Q, hq, hc, hb, hw⟩ := h
      refine ⟨Q.sum id, fun P hp hc' hb' => or_iff_not_imp_left.mpr ?_⟩
      exact fun hw' => he P hp hc' hb' hw' Q hq hc hb hw
    · exact ⟨0, fun P hp hc hb =>
        Or.inl (by_contra fun hw => h ⟨P, hp, hc, hb, hw⟩)⟩

theorem Bad.affine_push (hb : Bad S w h) (a : ℤ) (hm : m ≠ 0) :
    Bad (affine a m S) (2*a+m*w) (4*a+m*h) := by
  intro P hp hc hf
  obtain ⟨Q, hq, hQ, hf', rfl⟩ := exists_preimage_BF hm hp hc hf
  rw [affine_W hm, mem_affine_iff hm, sum_affine hm, hQ]
  exact (hb _ hq hQ hf').imp_right fun e => by rw [e]; rfl

theorem Bad.pull (hb : Bad (affine a m S) (2*a+m*w) h) (hm : m ≠ 0) :
    Bad S w ((h-4*a)/m) := by
  intro Q hq hc hf
  have hh := hb _ (affine_mono hq) ((card_affine hm).trans hc) ((affine_BF hm).mpr hf)
  rw [affine_W hm, mem_affine_iff hm, sum_affine hm, hc] at hh
  exact hh.imp_right fun e => affine_div_eq hm e

/-- A second attainable total keeps every bad W-target in the normalized lattice. -/
theorem transport_bad_targets (he : S = affine a m R) (hm : m ≠ 0)
    (hs : ∀ b : ℤ, ∃ Q ⊆ S, Q.card = 4 ∧ BF Q ∧ Q.sum id ≠ b)
    (hl : ∀ w ∈ L, ∃ h : ℤ, Bad S w h) :
    ∃ M : ZS, L = affine (2*a) m M ∧ M.card = L.card ∧
      ∀ w ∈ M, ∃ h : ℤ, Bad R w h := by
  subst S
  have hr : residue L (2*a) m := by
    intro w hw
    obtain ⟨h, hb⟩ := hl w hw
    obtain ⟨Q, hq, hc, hf, hn⟩ := hs h
    have hi := (hb _ hq hc hf).resolve_right hn
    obtain ⟨P, hp, rfl⟩ := subset_affine_iff.mp hq
    rw [affine_W hm] at hi
    exact affine_residue _ _ _ _ hi
  obtain ⟨M, rfl⟩ := hr.exists_affine
  refine ⟨M, rfl, (card_affine hm).symm, ?_⟩
  intro w hw
  obtain ⟨h, hb⟩ := hl _ (mem_affine_of_mem (2*a) m hw)
  exact ⟨_, hb.pull hm⟩

/-- Normalize the W or V condition appearing after a parity outsider is appended
to a weak five. An unattainable V target can be replaced by its integer quotient. -/
theorem normalize_WV_targets (s : Split S)
    (hV : ∀ v : ℤ, ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ v ∉ V P)
    (hl : ∀ w ∈ L, ∃ h : ℤ, ∀ P ⊆ S, P.card = 5 → BF P → w ∈ W P ∨ h ∈ V P) :
    ∃ M : ZS, L = affine (2*s.a) s.m M ∧ M.card = L.card ∧
      ∀ w ∈ M, ∃ h : ℤ, ∀ P ⊆ s.U ∪ s.E, P.card = 5 → BF P → w ∈ W P ∨ h ∈ V P := by
  have hr : residue L (2*s.a) s.m := by
    intro w hw
    obtain ⟨h, hh⟩ := hl w hw
    obtain ⟨P, hp, hc, hb, hn⟩ := hV h
    have hi := (hh _ hp hc hb).resolve_right hn
    obtain ⟨Q, _, he⟩ := subset_affine_iff.mp (hp.trans s.eq.subset)
    rw [← he, affine_W s.pos.ne'] at hi
    exact affine_residue _ _ _ _ hi
  obtain ⟨M, rfl⟩ := hr.exists_affine
  refine ⟨M, rfl, (card_affine s.pos.ne').symm, ?_⟩
  intro w hw
  obtain ⟨h, hh⟩ := hl _ (mem_affine_of_mem (2*s.a) s.m hw)
  refine ⟨(h-4*s.a)/s.m, ?_⟩
  intro P hp hc hb
  have hi := hh _ ((affine_mono hp).trans s.eq.symm.subset) ((card_affine s.pos.ne').trans hc)
    ((affine_BF s.pos.ne').mpr hb)
  rw [affine_W s.pos.ne', mem_affine_iff s.pos.ne', affine_V s.pos.ne'] at hi
  exact hi.imp_right (div_mem_of_mem_affine s.pos.ne')

end SevenOdd
