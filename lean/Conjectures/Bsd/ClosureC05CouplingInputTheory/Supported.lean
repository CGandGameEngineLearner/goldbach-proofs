import Conjectures.Bsd.ClosureC05CouplingInputTheory.DivLES

/-!
Adapted from OpenAI math (Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2):
OAI/NumberTheory/BSD/RADCOM/EC/Jet/{Thick,Supported}.lean.
Rectangle thickenings and finite-support width kernel lemmas.
-/

noncomputable section

namespace Conjectures.Bsd.C05Coupling.Kernel

open IsLocalRing CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space

variable {J : Type}

theorem pow_eq_zero {R : Type} [CommRing R] {s : Finset J} {u : J → R} {d : J → ℕ}
    (hu : ∀ j ∈ s, (u j) ^ (d j) = 0)
    {v} (hv : v ∈ Ideal.span (u '' (s : Set J)))
    {k} (hk : ∑ j ∈ s, d j ≤ k) (hk0 : s.Nonempty ∨ 0 < k) : v ^ k = 0 := by
  classical
  induction s using Finset.induction_on generalizing v k with
  | empty =>
    have : v = 0 := by simpa using hv
    rw [this, zero_pow]
    exact (hk0.resolve_left (by simp)).ne'
  | @insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert] at hv
    obtain ⟨a, z, hz, rfl⟩ := hv
    rw [Finset.sum_insert hj] at hk
    rw [add_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : d j ≤ i
    · rw [mul_pow, pow_eq_zero_of_le h (hu j (Finset.mem_insert_self ..)),
        mul_zero, zero_mul, zero_mul]
    · have hz' : z ^ (k - i) = 0 :=
        ih (fun j hj => hu _ (Finset.mem_insert_of_mem hj)) hz (by omega) (.inr (by omega))
      rw [hz', mul_zero, zero_mul]

variable {A : Type} [CommRing A] {X : Space A} {R S : LR A}

theorem eq_zero_map_iff {L : Line X} {u} (hu : u ∈ L.sects)
    (f : R →ₐ[A] S) (x : X R) :
    u (X.mapOne f x) = 0 ↔ f (u x) = 0 := by
  rw [L.map_sect_one hu]
  exact (Associated.symm ⟨_, mul_comm _ _⟩).eq_zero_iff

theorem eval_mem_span {L : J → Line X} {M : Line X} {u : J → X.Fn} {v : X.Fn} {s : Set J}
    (hu : ∀ j ∈ s, u j ∈ (L j).sects)
    (hv : v ∈ M.sects)
    (hz : ∀ ⦃S⦄ (x : X S), (∀ j ∈ s, u j x = 0) → v x = 0)
    (x : X R) :
    v x ∈ Ideal.span ((fun j => u j x) '' s) := by
  let I := Ideal.span ((fun j => u j x) '' s)
  change v x ∈ I
  by_cases h : I = ⊤
  · rw [h]; trivial
  have := Ideal.Quotient.nontrivial_iff.mpr h
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let f : R →ₐ[A] LR.of A (R ⧸ I) := Ideal.Quotient.mkₐ A I
  exact Ideal.Quotient.eq_zero_iff_mem.mp <| (eq_zero_map_iff hv f x).mp <| hz _ fun j hj =>
    (eq_zero_map_iff (hu j hj) f x).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span ⟨j, hj, rfl⟩))

theorem thick {L : J → Line X} {M : Line X} {u : J → X.Fn} {v : X.Fn} {s : Finset J}
    (hu : ∀ j ∈ s, u j ∈ (L j).sects)
    (hv : v ∈ M.sects)
    (hz : ∀ ⦃S⦄ (x : X S), (∀ j ∈ s, u j x = 0) → v x = 0)
    {d : J → ℕ} {k} (hk : ∑ j ∈ s, d j ≤ k) (hk0 : s.Nonempty ∨ 0 < k)
    {x : X R} (hx : ∀ j ∈ s, (u j x) ^ (d j) = 0) :
    (v x) ^ k = 0 :=
  pow_eq_zero (u := fun j => u j x) (v := v x) (s := s) (d := d) hx
    (eval_mem_span (u := u) (L := L) (v := v) (M := M) (s := s) hu hv hz x) hk hk0

private def duo {α : Type*} (a b : α) (t : Bool) : α := if t then a else b

theorem thick_two {L M N : Line X} {u v w : X.Fn}
    (hu : u ∈ L.sects) (hv : v ∈ M.sects) (hw : w ∈ N.sects)
    (hz : ∀ ⦃S⦄ (x : X S), u x = 0 → v x = 0 → w x = 0)
    {a b k : ℕ} (hk : a + b ≤ k)
    {x : X R} (hx : (u x) ^ a = 0) (hx' : (v x) ^ b = 0) :
    (w x) ^ k = 0 :=
  thick (L := duo L M) (u := duo u v) (d := duo a b) (s := Finset.univ)
    (by rintro (_ | _) _; exact hv; exact hu) hw
    (fun _ x h => hz x (h true (Finset.mem_univ _)) (h false (Finset.mem_univ _)))
    (by rw [Fintype.sum_bool]; exact hk) (.inl Finset.univ_nonempty)
    (by rintro (_ | _) _; exact hx'; exact hx)

theorem zero_dvd {u v : X.Fn} (h : u ∣ v) {x : X R} (hx : u x = 0) : v x = 0 := by
  obtain ⟨f, rfl⟩ := h
  rw [Fn.mul_apply, hx, zero_mul]

theorem zero_pow_dvd {u v : X.Fn} {k : ℕ} (h : u ^ k ∣ v) {x : X R} (hx : (u x) ^ k = 0) :
    v x = 0 := zero_dvd h hx

theorem nil_of_wall {u v : X.Fn} {k : ℕ} (h : Associated u (v ^ k))
    {x : X R} (hx : u x = 0) : (v x) ^ k = 0 := zero_dvd h.dvd hx

variable {E : Curve} [E.Smooth A]
variable {ι : Type} {c : ι → Color} {I : OptI A} {s : Finset ι}
variable {L M N : Line (E.powX A c)} {W V T : HMat ι}

structure Supported (I : OptI A) (s : Finset ι) (L : Line (E.powX A c)) (W : HMat ι) : Prop where
  has : E.HasWidth I c L W
  mask : L.pull (E.axes A c (Subtype.val : s → ι) ≫ E.pad A c Subtype.val) = L

namespace Supported

theorem sub (h : Supported I s L W) (g : Supported I s M V) :
    Supported I s (L - M) (W - V) where
  has := h.has.sub g.has
  mask := by rw [Line.pull_sub, h.mask, g.mask]

theorem sum {s' : Finset J} {L : J → Line (E.powX A c)} {W : J → HMat ι}
    (h : ∀ j ∈ s', Supported I s (L j) (W j)) :
    Supported I s (∑ j ∈ s', L j) (∑ j ∈ s', W j) where
  has := Curve.HasWidth.sum fun j hj => (h j hj).has
  mask := by
    rw [Line.pull_sum]
    exact Finset.sum_congr rfl fun j hj => (h j hj).mask

theorem width_mask (I : OptI A) (h : W.On s) :
    (E.width I c W).pull (E.axes A c (Subtype.val : s → ι) ≫ E.pad A c Subtype.val) =
      E.width I c W := by
  rw [Line.pull_comp, E.pull_width_pad I c _ Subtype.val_injective]
  exact E.width_restr_of_on I c h

theorem standard [CubeLaw] (h : W.Standard I.isSome c) (hs : W.On s) :
    Supported I s (E.width I c W) W where
  has := E.hasWidth I h
  mask := width_mask I hs

private theorem fixes :
    Fixes (E.axes A c (Subtype.val : s → ι) ≫ E.pad A c Subtype.val) := by
  intro L h x hx
  rw [← h, Line.pull_comp] at hx
  exact E.axes_sect c Subtype.val_injective hx

theorem padHas (h : Supported I s L W) :
    E.HasWidth I (c ∘ (Subtype.val : s → ι))
      (L.pull (E.pad A c Subtype.val)) (W.restr s) := by
  rw [← E.lin_select_adj I c Subtype.val_injective, W.restr_eq, ← HMat.pull_adj]
  exact h.has.pull (.adj (.select fun _ => rfl))

variable [Curve.RR] [DivLES]

theorem bpf (hN : Supported I s N T) (hL : Supported I s L W) (hM : Supported I s M V)
    (hpos : (T - W - V).PosDefOn s)
    {u v x : (E.powX A c).Fn} (hu : u ∈ L.sects) (hv : v ∈ M.sects)
    (hb : Bpf u v) (hx : x ∈ N.sects) :
    ∃ a ∈ (N - L).sects, ∃ b ∈ (N - M).sects, x = u * a + v * b := by
  have := Curve.RR.projective E A (c ∘ (Subtype.val : s → ι))
  exact bpf_via _ _ fixes hL.mask hM.mask hN.mask
    (((hN.sub hL).sub hM).padHas.acyclic hpos.restr) hu hv hb hx

theorem cuts (hN : Supported I s N T)
    {L : J → Line (E.powX A c)} {W : J → HMat ι} {u : J → (E.powX A c).Fn}
    {S : Finset J} {p : J → ℕ}
    (hL : ∀ j ∈ S, Supported I s (L j) (W j))
    (hpos : (T - ∑ j ∈ S, W j).PosDefOn s)
    (hn : ∀ j ∈ S, 0 ≤ W j)
    (hc : Cuts u S p)
    (hu : ∀ j ∈ S, u j ∈ (L j).sects)
    {x : (E.powX A c).Fn} (hx : x ∈ N.sects)
    (hz : ∀ ⦃R⦄ (P : E.powX A c R), (∀ j ∈ S, u j P = 0) → x P = 0) :
    ∃ z : J → (E.powX A c).Fn, (∀ j ∈ S, z j ∈ (N - L j).sects) ∧ x = ∑ j ∈ S, u j * z j := by
  have := Curve.RR.projective E A (c ∘ (Subtype.val : s → ι))
  refine hc.decompose_via _ _ (E.pad_axes A c Subtype.val_injective)
    fixes hN.mask (fun j hj => (hL j hj).mask) hu ?_ hx hz
  intro t ht
  have hpt : (T - ∑ j ∈ t, W j).PosDefOn s := hpos.of_le (sub_le_sub_left
    (Finset.sum_le_sum_of_subset_of_nonneg ht fun j hj _ => hn j hj) T)
  exact (hN.sub (sum (fun j hj => hL j (ht hj)))).padHas.acyclic hpt.restr

end Supported

variable [CubeLaw] [Curve.RR] [DivLES]

theorem cuts_width (hT : T.Standard I.isSome c) (hs : T.On s)
    {W : J → HMat ι} {u : J → (E.powX A c).Fn} {S : Finset J} {p : J → ℕ}
    (hw : ∀ j ∈ S, (W j).Standard I.isSome c) (hws : ∀ j ∈ S, (W j).On s)
    (hpos : (T - ∑ j ∈ S, W j).PosDefOn s)
    (hn : ∀ j ∈ S, 0 ≤ W j)
    (hc : Cuts u S p)
    (hu : ∀ j ∈ S, u j ∈ (E.width I c (W j)).sects)
    {x} (hx : x ∈ (E.width I c T).sects)
    (hz : ∀ ⦃R⦄ (P : E.powX A c R), (∀ j ∈ S, u j P = 0) → x P = 0) :
    ∃ z : J → (E.powX A c).Fn, (∀ j ∈ S, z j ∈ (E.width I c (T - W j)).sects) ∧
      x = ∑ j ∈ S, u j * z j := by
  obtain ⟨z, hz, e⟩ := Supported.cuts (.standard hT hs)
    (fun j hj => .standard (hw j hj) (hws j hj)) hpos hn hc hu hx hz
  refine ⟨z, fun j hj => ?_, e⟩
  rw [E.width_sub I (hw j hj)]
  exact hz j hj

def pair {α : Type*} (a b : α) (p : Bool) : α := if p then b else a

def Two {X : Space A} (u v : X.Fn) : Prop := Cuts (pair u v) Finset.univ (pair 0 1)

omit [E.Smooth A] [CubeLaw] [Curve.RR] [DivLES] in
theorem Two.intro {X : Space A} {u v : X.Fn}
    (hu : CanCut (pair u v) ∅ false) (hv : CanCut (pair u v) {false} true) : Two u v := by
  intro i _ t _ hit hp he
  cases i
  · have : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      rintro (_ | _)
      · exact hit
      exact fun h => Nat.not_succ_le_zero _ (hp _ h))
    rwa [this]
  · have hf : false ∈ t := he false (Finset.mem_univ _) (by decide)
    have : t = {false} := Finset.ext (by rintro (_ | _) <;> simp [hf, hit])
    rwa [this]

theorem Two.width {u v : (E.powX A c).Fn} (hc : Two u v)
    (hT : T.Standard I.isSome c) (hs : T.On s)
    (hw : W.Standard I.isSome c) (hws : W.On s)
    (hv : V.Standard I.isSome c) (hvs : V.On s)
    (hpos : (T - W - V).PosDefOn s)
    (hn : 0 ≤ W) (hn' : 0 ≤ V)
    (hu : u ∈ (E.width I c W).sects)
    (hu' : v ∈ (E.width I c V).sects)
    {x} (hx : x ∈ (E.width I c T).sects)
    (hz : ∀ ⦃R⦄ (P : E.powX A c R), u P = 0 → v P = 0 → x P = 0) :
    ∃ a ∈ (E.width I c (T - W)).sects, ∃ b ∈ (E.width I c (T - V)).sects,
      x = u * a + v * b := by
  simp only [Two] at hc
  have hpos' : (T - ∑ i, pair W V i).PosDefOn s := by
    rw [Fintype.sum_bool, add_comm, ← sub_sub]
    exact hpos
  obtain ⟨z, hz', e⟩ := cuts_width hT hs
    (by rintro (_ | _) _; exact hw; exact hv)
    (by rintro (_ | _) _; exact hws; exact hvs)
    hpos'
    (by rintro (_ | _) _; exact hn; exact hn')
    hc (by rintro (_ | _) _; exact hu; exact hu')
    hx (fun _ P h => hz P (h false (Finset.mem_univ _)) (h true (Finset.mem_univ _)))
  rw [Fintype.sum_bool, add_comm] at e
  exact ⟨_, hz' false (Finset.mem_univ _), _, hz' true (Finset.mem_univ _), e⟩

end Conjectures.Bsd.C05Coupling.Kernel
