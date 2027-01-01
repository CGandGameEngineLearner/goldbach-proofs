
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic


/-! The two descriptions of the filtration are dual in spirit. The range tests
give hard Lefschetz by cancellation. Peeling off the last nonzero iterate gives
the generator description and comparison with an arbitrary filtration. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev
open Module LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {N : Module.End K V} {m : ℕ}

theorem iter (N : Module.End K V) (a b : ℕ) (x : V) :
    (N ^ (a + b)) x = (N ^ a) ((N ^ b) x) := by rw [pow_add, mul_apply_eq_comp]

theorem kill {x : V} {a b : ℕ} (h : (N ^ a) x = 0) (hab : a ≤ b) :
    (N ^ b) x = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_comm, iter, h, map_zero]

/-- Range tests involve only nonnegative exponents. -/
def M (N : Module.End K V) (k : ℤ) : Submodule K V :=
  ⨅ a : ℕ, ⨅ b : ℕ, ⨅ (_ : (b : ℤ) ≤ 2 * a - k),
    (LinearMap.range (N ^ b)).comap (N ^ a)

theorem test {x : V} {k : ℤ} :
    x ∈ M N k ↔ ∀ a b : ℕ, (b : ℤ) ≤ 2 * a - k → ∃ y, (N ^ b) y = (N ^ a) x := by
  simp only [M, Submodule.mem_iInf, Submodule.mem_comap, mem_range]

theorem inRange (N : Module.End K V) {a b : ℕ} (h : b ≤ a) (x : V) :
    ∃ y, (N ^ b) y = (N ^ a) x := by
  exact ⟨(N ^ (a-b)) x, by rw [← iter, Nat.add_sub_of_le h]⟩

theorem increasing (N : Module.End K V) : Monotone (M N) := by
  intro i j hij x hx
  exact test.mpr fun a b h => test.mp hx a b (by omega)

theorem lower {k l : ℤ} {a : ℕ} (e : k - 2 * a = l) {x : V} (hx : x ∈ M N k) :
    (N ^ a) x ∈ M N l := by
  refine test.mpr fun i j hj => ?_
  rw [← iter]
  exact test.mp hx _ _ (by omega)

theorem kernel {x : V} {r : ℕ} (h : (N ^ (r + 1)) x = 0) : x ∈ M N r := by
  refine test.mpr fun a b hb => ?_
  by_cases ha : r < a
  · exact ⟨0, by rw [map_zero, kill h ha]⟩
  exact inRange N (by omega) x

theorem top (hn : N ^ (m+1) = 0) : M N m = ⊤ := by
  exact top_unique fun x _ => kernel (by rw [hn]; rfl)

theorem bottom (hn : N ^ (m+1) = 0) : M N (-(m : ℤ)-1) = ⊥ := by
  refine bot_unique fun x hx => ?_
  obtain ⟨y, hy⟩ := test.mp hx 0 (m+1) (by omega)
  simpa [hn, eq_comm] using hy

theorem liftNegative {k : ℕ} {x : V} (hx : x ∈ M N (-(k : ℤ))) :
    ∃ y ∈ M N k, (N ^ k) y = x := by
  obtain ⟨y, hy⟩ := test.mp hx 0 k (by omega)
  rw [pow_zero, one_apply_eq_self] at hy
  refine ⟨y, test.mpr fun a b hb => ?_, hy⟩
  by_cases ha : k ≤ a
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_comm, iter, hy]
    exact test.mp hx _ _ (by omega)
  exact inRange N (by omega) y

theorem cancel {k : ℕ} {x : V} (hx : (N ^ k) x ∈ M N (-(k : ℤ)-1)) :
    x ∈ M N ((k : ℤ)-1) := by
  refine test.mpr fun a b hb => ?_
  by_cases ha : k ≤ a
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_comm, iter]
    exact test.mp hx _ _ (by omega)
  exact inRange N (by omega) x

/-- The universal property of the sum of images of kernels. -/
theorem generate (hn : N ^ (m+1) = 0) {k : ℤ} {S : Submodule K V}
    (step : ∀ (i r : ℕ) (y : V), (r : ℤ) - 2*i ≤ k →
      (N ^ (r+1)) y = 0 → (N ^ i) y ∈ S) : M N k ≤ S := by
  suffices ∀ (d : ℕ) (x : V), x ∈ M N k → (N ^ d) x = 0 → x ∈ S from
    fun x hx => this _ x hx (by rw [hn]; rfl)
  intro d
  induction d with
  | zero => intro x _ h; simp only [pow_zero, one_apply_eq_self] at h; rw [h]; exact S.zero_mem
  | succ d ih =>
    intro x hx hd
    by_cases h : (d : ℤ) ≤ k
    · simpa using step 0 d x (by omega) hd
    let i := ((d : ℤ) - k).toNat
    have hi : (i : ℤ) = d - k := by omega
    obtain ⟨y, hy⟩ := test.mp hx d (d+i) (by omega)
    have hz : (N ^ (d+i+1)) y = 0 := by
      rw [Nat.add_comm _ 1, iter, hy, ← iter, Nat.add_comm, hd]
    have hm : (N ^ i) y ∈ M N k :=
      lower (a := i) (by omega) (kernel hz)
    have hs := ih (x - (N ^ i) y) ((M N k).sub_mem hx hm) (by
      rw [map_sub, ← iter, hy, sub_self])
    exact (S.sub_mem_iff_left (step i (d+i) y (by omega) hz)).mp hs

/-- Graded piece of a filtration. -/
abbrev Gr (F : ℤ → Submodule K V) (k : ℤ) :=
  (F k) ⧸ (F (k-1)).submoduleOf (F k)

def cls {F : ℤ → Submodule K V} {k : ℤ} (x : V) (h : x ∈ F k) : Gr F k :=
  Submodule.Quotient.mk (⟨x,h⟩ : F k)

theorem cls_zero {F : ℤ → Submodule K V} {k : ℤ} {x : V} {h : x ∈ F k} :
    cls x h = 0 ↔ x ∈ F (k-1) :=
  Submodule.Quotient.mk_eq_zero _

theorem represent {F : ℤ → Submodule K V} {k : ℤ} (z : Gr F k) :
    ∃ (x : V) (h : x ∈ F k), cls x h = z := by
  obtain ⟨⟨x,h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨x,h,rfl⟩

def graded {F : ℤ → Submodule K V} {k l : ℤ} (T : Module.End K V)
    (h : ∀ x ∈ F k, T x ∈ F l) (h' : ∀ x ∈ F (k-1), T x ∈ F (l-1)) :
    Gr F k →ₗ[K] Gr F l :=
  Submodule.mapQ _ _ (T.restrict h) (fun x hx => h' x hx)

structure Lowers (N : Module.End K V) (F : ℤ → Submodule K V) : Prop where
  shift : ∀ (k : ℤ) (x : V), x ∈ F k → N x ∈ F (k-2)

variable {F : ℤ → Submodule K V}

theorem Lowers.pow (h : Lowers N F) {k l : ℤ} {a : ℕ} (e : k - 2*a = l)
    {x : V} (hx : x ∈ F k) : (N ^ a) x ∈ F l := by
  subst l
  induction a with
  | zero => simpa using hx
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, show k - 2*((a+1 : ℕ) : ℤ) = k-2*a-2 by omega]
    exact h.shift _ _ ih

def Lowers.hardMap (h : Lowers N F) (a : ℕ) : Gr F a →ₗ[K] Gr F (-(a : ℤ)) :=
  graded (N ^ a) (fun _ hx => h.pow (by omega) hx) (fun _ hx => h.pow (by omega) hx)

structure Deligne (N : Module.End K V) (m : ℕ) (F : ℤ → Submodule K V)
    : Prop extends Lowers N F where
  mono : Monotone F
  start : F (-(m : ℤ)-1) = ⊥
  stop : F m = ⊤
  hard : ∀ a, Function.Bijective (toLowers.hardMap a)

theorem canonical (hn : N ^ (m+1) = 0) : Deligne N m (M N) := by
  have h : Lowers N (M N) := ⟨fun k x hx => by simpa using
    (lower (a := 1) (l := k-2) (by omega) hx)⟩
  refine ⟨h, increasing N, bottom hn, top hn, fun a => ⟨?_, ?_⟩⟩
  · refine LinearMap.ker_eq_bot.mp (bot_unique <| fun z hz => ?_)
    obtain ⟨x,hx,rfl⟩ := represent z
    apply cls_zero.mpr
    exact (cancel (k := a) (cls_zero (F := M N) (k := -(a : ℤ))
      (h := lower (a := a) (by omega) hx) |>.mp hz))
  · intro z
    obtain ⟨x,hx,rfl⟩ := represent z
    obtain ⟨y,hy,rfl⟩ := liftNegative hx
    exact ⟨cls y hy, rfl⟩

theorem Deligne.contains (h : Deligne N m F) (hn : N ^ (m+1) = 0) (k : ℤ) :
    M N k ≤ F k := by
  apply generate hn
  intro i r x he hx
  have hu : x ∈ F r := by
    by_cases hm : m ≤ r
    · exact h.mono (by exact_mod_cast hm : (m : ℤ) ≤ r) (by rw [h.stop]; trivial)
    suffices ∀ a : ℕ, r ≤ a → a ≤ m → x ∈ F a from this r le_rfl (by omega)
    intro a ha ham
    induction ham using Nat.decreasingInduction with
    | self => rw [h.stop]; trivial
    | of_succ a _ ih =>
      have hy := ih (by omega)
      have ht : h.toLowers.hardMap (a+1) (cls x hy) = 0 := by
        apply (cls_zero (F := F) (k := -((a+1 : ℕ) : ℤ))
          (h := h.toLowers.pow (a := a+1) (by omega) hy)).mpr
        rw [kill hx (by omega : r+1 ≤ a+1)]
        exact Submodule.zero_mem _
      have hb := cls_zero.mp ((h.hard (a+1)).1 (ht.trans (map_zero _).symm))
      simpa using hb
  exact h.mono he (h.toLowers.pow rfl hu)

def Deligne.iso (h : Deligne N m F) (a : ℕ) : Gr F a ≃ₗ[K] Gr F (-(a : ℤ)) :=
  LinearEquiv.ofBijective _ (h.hard a)

section Dimension
variable [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem Deligne.dimGr (h : Deligne N m F) (a : ℕ) :
    finrank K (Gr F a) = finrank K (Gr F (-(a : ℤ))) := (h.iso a).finrank_eq

theorem dimStep (h : Monotone F) (k : ℤ) :
    finrank K (Gr F k) + finrank K (F (k-1)) = finrank K (F k) := by
  have e := Submodule.submoduleOfEquivOfLe (h (show k-1 ≤ k by omega))
  rw [← e.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

theorem Deligne.reflection (h : Deligne N m F) (k : ℤ) :
    finrank K (F k) + finrank K (F (-k-1)) = finrank K V := by
  have aux (a : ℕ) : finrank K (F a) + finrank K (F (-(a : ℤ)-1)) = finrank K V := by
    by_cases ha : m ≤ a
    · have hu := top_unique ((h.stop ▸ le_rfl : ⊤ ≤ F m).trans
        (h.mono (show (m : ℤ) ≤ a by omega)))
      have hl := bot_unique ((h.mono (show -(a : ℤ)-1 ≤ -(m : ℤ)-1 by omega)).trans
        h.start.le)
      rw [hu, hl]; simp
    suffices ∀ b : ℕ, b ≤ m →
        finrank K (F b) + finrank K (F (-(b : ℤ)-1)) = finrank K V from this a (by omega)
    intro b hb
    induction hb using Nat.decreasingInduction with
    | self => rw [h.start, h.stop]; simp
    | of_succ b _ ih =>
      have hp := dimStep h.mono (↑(b+1 : ℕ))
      have hn := dimStep h.mono (-↑(b+1 : ℕ))
      rw [h.dimGr, show ((b+1 : ℕ) : ℤ)-1 = b by omega] at hp
      rw [show -(b : ℤ)-1 = -↑(b+1 : ℕ) by omega]
      omega
  by_cases hk : 0 ≤ k
  · have := aux k.toNat; rw [Int.toNat_of_nonneg hk] at this; exact this
  have e : ((-k-1).toNat : ℤ) = -k-1 := by omega
  rw [add_comm]
  have := aux (-k-1).toNat
  rw [e, show -(-k-1)-1 = k by omega] at this
  exact this

theorem unique (hn : N ^ (m+1) = 0) (h : Deligne N m F) : M N = F := by
  funext k
  apply Submodule.eq_of_le_of_finrank_eq (h.contains hn k)
  have h₁ := Submodule.finrank_mono (h.contains hn k)
  have h₂ := Submodule.finrank_mono (h.contains hn (-k-1))
  have h₃ := h.reflection k
  have h₄ := (canonical hn).reflection k
  omega

theorem monodromyFiltration (hn : N ^ (m+1) = 0) :
    ∃! F, Deligne N m F := ⟨M N, canonical hn, fun _ h => (unique hn h).symm⟩
end Dimension

variable {W : Type*} [AddCommGroup W] [Module K W] {T : Module.End K W}

theorem intertwine (f : V →ₗ[K] W) (h : ∀ x, f (N x) = T (f x))
    (a : ℕ) (x : V) : f ((N ^ a) x) = (T ^ a) (f x) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', pow_succ' T, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

theorem functorial (f : V →ₗ[K] W) (h : ∀ x, f (N x) = T (f x))
    {k : ℤ} {x : V} (hx : x ∈ M N k) : f x ∈ M T k := by
  refine test.mpr fun a b hb => ?_
  obtain ⟨y, hy⟩ := test.mp hx a b hb
  exact ⟨f y, by rw [← intertwine f h, hy, intertwine f h]⟩

theorem directSum (N : Module.End K V) (T : Module.End K W) (k : ℤ) :
    M (N.prodMap T) k = (M N k).prod (M T k) := by
  apply le_antisymm
  · intro x hx
    exact ⟨functorial (fst K V W) (fun _ => rfl) hx,
      functorial (snd K V W) (fun _ => rfl) hx⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have h₁ := functorial (N := N) (T := N.prodMap T) (inl K V W)
    (by intro z; simp) hx
  have h₂ := functorial (N := T) (T := N.prodMap T) (inr K V W)
    (by intro z; simp) hy
  simpa using (M (N.prodMap T) k).add_mem h₁ h₂

end LanglandsGaloisGeo.WeightsChebotarev
