import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P07Spectators
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P06Precision
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P068
-- SPDX-License-Identifier: Apache-2.0

/-! Finite families of operators are sampled together, hence equalities
between branches and all the local conditions hold for the same outputs. -/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
variable {K I J A : Type} [Field K] {d : Scripts K} (c : Frame d I)

structure Pictures (M : A → d.Lo) where
  atIndex (i : A) : Picture c (M i)

namespace Pictures
variable {c} {M N : A → d.Lo} (p : Pictures c M) (q : Pictures c N)

def Shows (y : RG I) (B : A → d.Hi) := ∀ i, (p.atIndex i).Shows y (B i)

def Sends (P : (A → d.Hi) → Prop) := c.Sends fun y => ∀ B, p.Shows y B → P B

def pull {z : LG J} {f : J → I} (e : lm f z = c.x) : Pictures (c.pull e) M :=
  ⟨fun i => (p.atIndex i).pull e⟩

theorem realize {y : RG I} (hy : c.Fits y) : ∃ B, p.Shows y B :=
  Classical.axiomOfChoice fun i => (p.atIndex i).realize hy

theorem collect [Finite A] (c : Frame d I) (M : A → d.Lo) :
    ∃ z : LG (Σ i, A → c.Table i), ∃ e : lm Sigma.fst z = c.x,
      Nonempty (Pictures (c.pull e) M) := by
  obtain ⟨z,e,h⟩ := Picture.family c M
  exact ⟨z,e,⟨⟨fun i => (h i).some⟩⟩⟩

def mul : Pictures c (M * N) := ⟨fun i => (p.atIndex i).mul (q.atIndex i)⟩

def add : Pictures c (M + N) := ⟨fun i => (p.atIndex i).add (q.atIndex i)⟩

def zero (c : Frame d I) : Pictures c (0 : A → d.Lo) := ⟨fun _ => Picture.zero c⟩

variable {p q} {y : RG I} {B C : A → d.Hi}

theorem Shows.pull (h : p.Shows y B) {z : LG J} {f : J → I}
    (eq : lm f z = c.x) {t : RG J} (e : rm f t = y) : (p.pull eq).Shows t B :=
  fun i => (h i).pull eq e

theorem Shows.mul (h : p.Shows y B) (k : q.Shows y C) (hy : c.Fits y) :
    (p.mul q).Shows y (B * C) := fun i => (h i).mul (k i) hy

theorem Shows.add (h : p.Shows y B) (k : q.Shows y C) (hy : c.Fits y) :
    (p.add q).Shows y (B + C) := fun i => (h i).add (k i) hy

theorem Shows.zero (hy : c.Fits y) : (Pictures.zero c).Shows y (0 : A → d.Hi) :=
  fun _ => Picture.Shows.zero hy

variable (p q)

theorem eq [Countable A] (e : M = N) :
    c.Sends (fun y => ∀ B C, p.Shows y B → q.Shows y C → B = C) := by
  have h := Frame.Sends.all (c := c) (A := A)
    (F := fun i y => ∀ b a, (p.atIndex i).Shows y b → (q.atIndex i).Shows y a → b = a)
    (fun i => (p.atIndex i).eq (q.atIndex i) (congrFun e i))
  exact h.mono fun _ _ k _ _ u v => funext fun i => k i _ _ (u i) (v i)

theorem each [Countable A] {F : A → d.Hi → Prop}
    (h : ∀ i, (p.atIndex i).Sends (F i)) :
    p.Sends (fun B => ∀ i, F i (B i)) :=
  (Frame.Sends.all (c := c) (F := fun i y => ∀ b, (p.atIndex i).Shows y b → F i b) h).mono
    fun _ _ k _ b i => k i _ (b i)

theorem linked [Countable A] {E : A → A → Prop} (h : ∀ i j, E i j → M i = M j) :
    p.Sends (fun B => ∀ i j, E i j → B i = B j) := by
  let F := fun i j y => ∀ b a, (p.atIndex i).Shows y b → (p.atIndex j).Shows y a →
    E i j → b = a
  have aux : ∀ i j, c.Sends (F i j) := by
    intro i j
    by_cases k : E i j
    · exact ((p.atIndex i).eq (p.atIndex j) (h i j k)).mono fun _ _ a _ _ v w _ => a _ _ v w
    · exact Frame.Sends.pure fun _ _ _ _ _ _ e => (k e).elim
  have r := Frame.Sends.all (c := c) (F := fun i y => ∀ j, F i j y)
    fun i => Frame.Sends.all (F := F i) (aux i)
  exact r.mono fun _ _ k _ b i j => k i j _ _ (b i) (b j)

end Pictures
end ArenaTransport

end

noncomputable section
namespace ArenaTransport.Pictures
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
variable {K I A : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {M : ℕ → A → d.Lo} {N : ℕ → A → d.Hi}

theorem sum (p : ∀ i, Pictures c (M i)) (n : ℕ) :
    ∃ q : Pictures c (∑ i ∈ Finset.range n, M i),
      ∀ {y : RG I}, c.Fits y → ∀ N : ℕ → A → d.Hi, (∀ i, (p i).Shows y (N i)) →
        q.Shows y (∑ i ∈ Finset.range n, N i) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact ⟨zero c,fun hy _ _ => Shows.zero hy⟩
  | succ n ih =>
    obtain ⟨q,h⟩ := ih
    rw [Finset.sum_range_succ]
    refine ⟨q.add (p n),?_⟩
    intro y hy N u
    rw [Finset.sum_range_succ]
    exact (h hy N u).add (u n) hy

theorem collectSeries [Finite A] (c : Frame d I) (M : ℕ → A → d.Lo) (n : ℕ) :
    ∃ z : LG (Σ i, (Fin (n+1) × A) → c.Table i), ∃ e : lm Sigma.fst z = c.x,
      ∀ r : ℕ, Nonempty (Pictures (c.pull e) (M (min r n))) := by
  obtain ⟨z,e,h⟩ := Picture.family c (fun i : Fin (n+1) × A => M i.1.val i.2)
  exact ⟨z,e,fun r => ⟨⟨fun a => (h (⟨min r n,Nat.lt_succ_of_le (min_le_right r n)⟩,a)).some⟩⟩⟩

theorem collectPath (c : Frame d I) (M : ℕ → d.Lo) (n : ℕ) :
    ∃ z : LG (Σ i, Fin (n+1) → c.Table i), ∃ e : lm Sigma.fst z = c.x,
      ∀ r : ℕ, Nonempty (Picture (c.pull e) (M (min r n))) := by
  obtain ⟨z,e,h⟩ := Picture.family c (fun i : Fin (n+1) => M i.val)
  exact ⟨z,e,fun r => h ⟨min r n,Nat.lt_succ_of_le (min_le_right r n)⟩⟩

theorem truncateSum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
  Finset.sum_congr rfl fun _ hi => congrArg _ (min_eq_left (Finset.mem_range.mp hi).le)

end ArenaTransport.Pictures

end

/-! Passing a finite path and all its vertex and step certificates at once.
Only the part of the path up to the prescribed endpoint is sampled.
The extension beyond it is constant. -/
noncomputable section
namespace ArenaTransport.Picture
variable {I K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {M N : d.Lo} (p : Picture c M) (q : Picture c N)

def SendsPair (P : d.Hi → d.Hi → Prop) :=
  c.Sends fun y => ∀ B C, p.Shows y B → q.Shows y C → P B C

theorem path {P : d.Hi → Prop} {F : d.Hi → d.Hi → Prop}
    (X : ℕ → d.Lo) (n : ℕ) (a : X 0 = M) (b : X n = N)
    (point : ∀ {J : Type} {z : LG J} {f : J → I} (e : lm f z = c.x)
      (i : ℕ) (u : Picture (c.pull e) (X i)), u.Sends P)
    (step : ∀ {J : Type} {z : LG J} {f : J → I} (e : lm f z = c.x)
      (i : ℕ), i < n → ∀ {A B : d.Lo}, A = X i → B = X (i+1) →
      ∀ (u : Picture (c.pull e) A) (v : Picture (c.pull e) B), u.SendsPair v F) :
    p.SendsPair q fun A B => ∃ Y : ℕ → d.Hi, Y 0 = A ∧ Y n = B ∧
      (∀ i, P (Y i)) ∧ (∀ i, i < n → F (Y i) (Y (i+1))) := by
  obtain ⟨z,e,h⟩ := Pictures.collectPath c X n
  let w := c.pull e
  let t (i : ℕ) : Picture w (X (min i n)) := (h i).some
  have l := (t 0).eq (p.pull e) ((congrArg X (min_eq_left (Nat.zero_le n))).trans a)
  have r := (t n).eq (q.pull e) ((congrArg X (min_self n)).trans b)
  have ok := Frame.Sends.all (c := w)
    (F := fun i y => ∀ A, (t i).Shows y A → P A)
    (fun i => point e (min i n) (t i))
  have line := Frame.Sends.all (c := w) (A := Fin n)
    (F := fun i y => ∀ A B, (t i.val).Shows y A → (t (i.val+1)).Shows y B → F A B)
    (fun i => step e i.val i.isLt (congrArg X (min_eq_left i.isLt.le))
      (congrArg X (min_eq_left i.isLt)) (t i.val) (t (i.val+1)))
  apply Frame.Sends.pullback e
  apply ((l.both r).both (ok.both line)).mono
  intro y hy g A B ha hb
  choose Y hY using fun i => (t i).realize hy
  exact ⟨Y,g.1.1 _ _ (hY 0) (ha.pull e rfl),g.1.2 _ _ (hY n) (hb.pull e rfl),
    fun i => g.2.1 i _ (hY i),fun i hi => g.2.2 ⟨i,hi⟩ _ _ (hY i) (hY (i+1))⟩

end ArenaTransport.Picture

end

/-! Locality, equality on blocks, and the gauge equation for every branch. -/
noncomputable section
namespace ArenaTransport.Pictures
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb)
variable {I K A : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {X : A → d.Lo} {Y : A → d.Hi}

def ofOperators (g : ∀ i, Operators c.space (X i) (Y i)) : Pictures c X :=
  ⟨fun i => (g i).picture⟩

theorem showsOperators (g : ∀ i, Operators c.space (X i) (Y i)) {y : RG I} (hy : c.Fits y) :
    (ofOperators g).Shows y Y := fun i => (g i).shows hy

theorem Sends.both {p : Pictures c X} {P Q : (A → d.Hi) → Prop}
    (h : p.Sends P) (k : p.Sends Q) : p.Sends fun B => P B ∧ Q B :=
  (Frame.Sends.both h k).mono fun _ _ a B r => ⟨a.1 B r, a.2 B r⟩

variable [Finite A] {q : Nat.Primes} (w : A → FinEmb K q) (E : A → A → Prop)

def Coeffs (C : A → d.Hi) :=
  (∀ i, RFS.Op.Local (w i) (C i)) ∧ (∀ i j, E i j → C i = C j)

theorem coeffs {C : A → d.Lo} (p : Pictures c C)
    (h : ∀ i, Op.Local (w i) (C i)) (e : ∀ i j, E i j → C i = C j) :
    p.Sends (Coeffs (d := d) w E) :=
  (p.each (F := fun i => RFS.Op.Local (w i))
    (fun i => (p.atIndex i).localAt (w i) (h i))).both (p.linked e)

theorem convolution (p : Pictures c X) (n : ℕ) (C : ℕ → A → d.Lo)
    {G : ℕ → A → d.Lo} {H : ℕ → A → d.Hi}
    (g : ∀ r i, Operators c.space (G r i) (H r i))
    (h : ∀ r, (∀ i, Op.Local (w i) (C r i)) ∧ (∀ i j, E i j → C r i = C r j))
    (eq : (∑ r ∈ Finset.range n, C r * G r) * X = G 0) :
    p.Sends fun Y => ∃ D : ℕ → A → d.Hi, (∀ r, Coeffs (d := d) w E (D r)) ∧
      (∑ r ∈ Finset.range n, D r * H r) * Y = H 0 := by
  obtain ⟨z,e,b⟩ := collectSeries c C n
  let t := c.pull e
  let u (r : ℕ) := (b r).some
  let v (r : ℕ) := (ofOperators (g r)).pull e
  obtain ⟨s,hs⟩ := sum (M := fun r => C (min r n) * G r) (fun r => (u r).mul (v r)) n
  have eq' : (∑ r ∈ Finset.range n, C (min r n) * G r) * X = G 0 := by
    refine Eq.trans ?_ eq
    exact congrArg (· * X) (Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.mp hi).le])
  have he := (s.mul (p.pull e)).eq (v 0) eq'
  have hu := Frame.Sends.all (c := t)
    (F := fun r y => ∀ D, (u r).Shows y D → Coeffs (d := d) w E D)
    (fun r => coeffs w E (u r) (h _).1 (h _).2)
  apply Frame.Sends.pullback e
  apply (hu.both he).mono
  intro y hy a B k
  choose D hd using fun r => (u r).realize hy
  have hv (r : ℕ) : (v r).Shows y (H r) :=
    (showsOperators (g r) (hy.project e)).pull e rfl
  have ht := hs hy (fun r => D r * H r) (fun r => (hd r).mul (hv r) hy)
  exact ⟨D,fun r => a.1 r _ (hd r),a.2 _ _ (ht.mul (k.pull e rfl) hy) (hv 0)⟩

end ArenaTransport.Pictures

end

/-! Combining countably many requirements on the same indexed family. -/
noncomputable section
namespace ArenaTransport.Pictures
variable {I K A : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {M : A → d.Lo} {p : Pictures c M}
variable {P Q : (A → d.Hi) → Prop}

theorem Sends.mono (h : p.Sends P) (k : ∀ B, P B → Q B) : p.Sends Q :=
  Frame.Sends.mono h fun _ _ h' B b => k B (h' B b)

theorem Sends.all {T : Type*} [Countable T]
    {F : T → (A → d.Hi) → Prop} (h : ∀ i, p.Sends (F i)) :
    p.Sends fun B => ∀ i, F i B :=
  (Frame.Sends.all (c := c) (F := fun i y => ∀ B, p.Shows y B → F i B) h).mono
    fun _ _ k _ b i => k i _ b

theorem Sends.imp {a : Prop} (h : a → p.Sends P) : p.Sends (fun B => a → P B) := by
  by_cases k : a
  · exact (h k).mono fun _ h' _ => h'
  · exact Frame.Sends.pure fun _ _ _ _ e => (k e).elim

theorem Sends.atIndex {i : A} {F : d.Hi → Prop} (h : (p.atIndex i).Sends F) :
    p.Sends fun B => F (B i) :=
  Frame.Sends.mono h fun _ _ a _ b => a _ (b i)

theorem exists_of_collect [Finite A] (c : Frame d I) (M : A → d.Lo)
    (P : (A → d.Hi) → Prop)
    (h : ∀ {J : Type} {z : LG J} {f : J → I} (e : lm f z = c.x)
      (p : Pictures (c.pull e) M), p.Sends P) :
    c.Sends fun _ => ∃ B, P B := by
  obtain ⟨z,e,⟨t⟩⟩ := collect c M
  apply Frame.Sends.pullback e
  apply Frame.Sends.mono (h e t)
  intro y hy k
  obtain ⟨B,b⟩ := t.realize hy
  exact ⟨B,k B b⟩

end ArenaTransport.Pictures

end

/-! Comparison using the standard part of the exponent. The argument
follows RFS.qExponent_strictMono with an arbitrary first representative. -/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory RankCircuits NSA Growth
open NSA.Pin21

theorem margin {r : RH ℕ} {p : Nat.Primes} {a b : ℝ}
    (hr : Much 2 1 (hnatCast r : fixed ℝ)) (lt : b < a) : Margin r p a b := by
  intro t h
  have e := RFS.hasSt_lt h (RFS.qExponent_hasSt hr p (-b))
    ((div_lt_div_iff_of_pos_right (RFS.prime_log_pos p)).mpr (neg_lt_neg lt))
  have l := (div_lt_div_iff_of_pos_right (RFS.Op.cast_pos hr)).mp e
  exact le_of_lt ((hintCast_lt (α := ℝ)).mp l)

end ArenaTransport

end
