import Mathlib
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.Defs
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.Analysis

namespace GeoShootAux

/-- `x` is enclosed by the triple `(p, n, e)` at scale `2^B`. -/
def Enc (B : ℕ) (t : Tri) (x : ℝ) : Prop :=
  |x * (2:ℝ)^B - ((t.1:ℝ) - (t.2.1:ℝ))| ≤ (t.2.2:ℝ)

def EncSt (B : ℕ) (st : St) (x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  Enc B st.1 x.1 ∧ Enc B st.2.1 x.2.1 ∧ Enc B st.2.2.1 x.2.2.1 ∧ Enc B st.2.2.2 x.2.2.2


section

/-- Newest-first enclosure: the entry followed by `i` further entries encloses `f i`. -/
def snd_RE (B : ℕ) (f : ℕ → ℝ) : List Tri → Prop
  | [] => True
  | x :: xs => Enc B x (f xs.length) ∧ snd_RE B f xs

/-- Oldest-first enclosure: the entry at position `i` encloses `f i`. -/
def snd_FE (B : ℕ) : (ℕ → ℝ) → List Tri → Prop
  | _, [] => True
  | f, x :: xs => Enc B x (f 0) ∧ snd_FE B (fun i => f (i+1)) xs

theorem snd_RE_cons {B : ℕ} {f : ℕ → ℝ} {x : Tri} {xs : List Tri} :
    snd_RE B f (x :: xs) ↔ (Enc B x (f xs.length) ∧ snd_RE B f xs) := Iff.rfl

theorem snd_FE_cons {B : ℕ} {f : ℕ → ℝ} {x : Tri} {xs : List Tri} :
    snd_FE B f (x :: xs) ↔ (Enc B x (f 0) ∧ snd_FE B (fun i => f (i+1)) xs) := Iff.rfl

theorem snd_RE_nil {B : ℕ} {f : ℕ → ℝ} : snd_RE B f [] := trivial

theorem snd_FE_nil {B : ℕ} {f : ℕ → ℝ} : snd_FE B f [] := trivial

theorem snd_RE_tail {B : ℕ} {f : ℕ → ℝ} : ∀ {l : List Tri}, snd_RE B f l → snd_RE B f l.tail
  | [], _ => snd_RE_nil
  | _ :: _, h => (snd_RE_cons.mp h).2

theorem snd_FE_snoc (B : ℕ) : ∀ (l : List Tri) (f : ℕ → ℝ) (x : Tri),
    snd_FE B f l → Enc B x (f l.length) → snd_FE B f (l ++ [x]) := by
  intro l
  induction l with
  | nil =>
    intro f x _ hx
    rw [List.nil_append]
    exact snd_FE_cons.mpr ⟨hx, snd_FE_nil⟩
  | cons y ys ih =>
    intro f x h hx
    rw [List.cons_append]
    have h' := snd_FE_cons.mp h
    exact snd_FE_cons.mpr ⟨h'.1, ih _ x h'.2 hx⟩

theorem snd_RE_reverse (B : ℕ) (f : ℕ → ℝ) :
    ∀ l : List Tri, snd_RE B f l → snd_FE B f l.reverse := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [List.reverse_nil]
    exact snd_FE_nil
  | cons x xs ih =>
    intro h
    have h' := snd_RE_cons.mp h
    rw [List.reverse_cons]
    refine snd_FE_snoc B _ f x (ih h'.2) ?_
    rw [List.length_reverse]
    exact h'.1

theorem snd_mul_bound {a b X Y xe ye Xa Ya : ℝ} (ha : |a - X| ≤ xe) (hb : |b - Y| ≤ ye)
    (hX : |X| ≤ Xa) (hY : |Y| ≤ Ya) : |a * b - X * Y| ≤ Xa * ye + (Ya + ye) * xe := by
  have hb' : |b| ≤ Ya + ye := by
    have h0 : |Y + (b - Y)| ≤ |Y| + |b - Y| := abs_add_le Y (b - Y)
    have h1 : Y + (b - Y) = b := by ring
    rw [h1] at h0
    linarith
  have h1 : a * b - X * Y = (a - X) * b + X * (b - Y) := by ring
  rw [h1]
  have h2 : |(a - X) * b + X * (b - Y)| ≤ |(a - X) * b| + |X * (b - Y)| := abs_add_le _ _
  rw [abs_mul, abs_mul] at h2
  have h3 : |a - X| * |b| ≤ xe * (Ya + ye) :=
    mul_le_mul ha hb' (abs_nonneg _) (le_trans (abs_nonneg _) ha)
  have h4 : |X| * |b - Y| ≤ Xa * ye :=
    mul_le_mul hX hb (abs_nonneg _) (le_trans (abs_nonneg _) hX)
  have h5 : Xa * ye + (Ya + ye) * xe = xe * (Ya + ye) + Xa * ye := by ring
  linarith

theorem snd_dot_sound (B : ℕ) (f : ℕ → ℝ) :
    ∀ (xs ys : List Tri) (g : ℕ → ℝ) (P Q R : ℕ),
      snd_RE B f xs → snd_FE B g ys → ys.length = xs.length →
      |((2:ℝ)^B)^2 * (∑ j ∈ Finset.range xs.length, f (xs.length - 1 - j) * g j)
          + ((P:ℝ) - (Q:ℝ))
          - (((dot xs ys P Q R).1:ℝ) - ((dot xs ys P Q R).2.1:ℝ))|
        ≤ ((dot xs ys P Q R).2.2:ℝ) - (R:ℝ) := by
  intro xs
  induction xs with
  | nil =>
    intro ys g P Q R _ _ _
    simp [dot]
  | cons x xs ih =>
    intro ys g P Q R hx hy hlen
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hx' := snd_RE_cons.mp hx
      have hy' := snd_FE_cons.mp hy
      have hlen' : ys.length = xs.length := by simpa using hlen
      have IH := ih ys (fun i => g (i+1))
        (P + x.1*y.1 + x.2.1*y.2.1) (Q + x.1*y.2.1 + x.2.1*y.1)
        (R + (x.1+x.2.1)*y.2.2 + (y.1+y.2.1+y.2.2)*x.2.2) hx'.2 hy'.2 hlen'
      have hsum : ∑ j ∈ Finset.range (x :: xs).length, f ((x :: xs).length - 1 - j) * g j
          = (∑ j ∈ Finset.range xs.length, f (xs.length - 1 - j) * g (j+1))
            + f xs.length * g 0 := by
        rw [List.length_cons, Finset.sum_range_succ']
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          have hj : xs.length + 1 - 1 - (j + 1) = xs.length - 1 - j := by omega
          rw [hj]
      have hxe : |f xs.length * (2:ℝ)^B - ((x.1:ℝ) - (x.2.1:ℝ))| ≤ (x.2.2:ℝ) := hx'.1
      have hye : |g 0 * (2:ℝ)^B - ((y.1:ℝ) - (y.2.1:ℝ))| ≤ (y.2.2:ℝ) := hy'.1
      have hX : |(x.1:ℝ) - (x.2.1:ℝ)| ≤ (x.1:ℝ) + (x.2.1:ℝ) := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x.1, Nat.cast_nonneg (α := ℝ) x.2.1]
      have hY : |(y.1:ℝ) - (y.2.1:ℝ)| ≤ (y.1:ℝ) + (y.2.1:ℝ) := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) y.1, Nat.cast_nonneg (α := ℝ) y.2.1]
      have hprod := snd_mul_bound hxe hye hX hY
      rw [dot, hsum]
      generalize dot xs ys (P + x.1*y.1 + x.2.1*y.2.1) (Q + x.1*y.2.1 + x.2.1*y.1)
        (R + (x.1+x.2.1)*y.2.2 + (y.1+y.2.1+y.2.2)*x.2.2) = r at IH ⊢
      push_cast at IH
      have IH' := abs_le.mp IH
      have hprod' := abs_le.mp hprod
      rw [abs_le]
      constructor <;> nlinarith [IH'.1, IH'.2, hprod'.1, hprod'.2]

theorem snd_div_hi (P D : ℕ) (hD : 0 < D) : (P:ℝ) / (D:ℝ) < ((P / D : ℕ) : ℝ) + 1 := by
  have hD' : (0:ℝ) < (D:ℝ) := by exact_mod_cast hD
  rw [div_lt_iff₀ hD']
  have h1 : P < D * (P / D + 1) := Nat.lt_mul_div_succ P hD
  have h2 : (P:ℝ) < (D:ℝ) * (((P / D : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  linarith

theorem snd_div_enc {D : ℕ} (hD : 0 < D) (P Q R : ℕ) (z : ℝ)
    (hz : |z - ((P:ℝ) - (Q:ℝ))| ≤ (R:ℝ)) :
    |z / (D:ℝ) - (((P / D : ℕ) : ℝ) - ((Q / D : ℕ) : ℝ))| ≤ ((R / D : ℕ) : ℝ) + 2 := by
  have hD' : (0:ℝ) < (D:ℝ) := by exact_mod_cast hD
  have hP1 : ((P / D : ℕ) : ℝ) ≤ (P:ℝ) / (D:ℝ) := Nat.cast_div_le
  have hP2 := snd_div_hi P D hD
  have hQ1 : ((Q / D : ℕ) : ℝ) ≤ (Q:ℝ) / (D:ℝ) := Nat.cast_div_le
  have hQ2 := snd_div_hi Q D hD
  have hR2 := snd_div_hi R D hD
  have hz' : |z / (D:ℝ) - ((P:ℝ) / (D:ℝ) - (Q:ℝ) / (D:ℝ))| ≤ (R:ℝ) / (D:ℝ) := by
    have e : z / (D:ℝ) - ((P:ℝ) / (D:ℝ) - (Q:ℝ) / (D:ℝ)) = (z - ((P:ℝ) - (Q:ℝ))) / (D:ℝ) := by
      ring
    rw [e, abs_div, abs_of_pos hD']
    exact div_le_div_of_nonneg_right hz hD'.le
  have hz'' := abs_le.mp hz'
  rw [abs_le]
  constructor <;> linarith [hz''.1, hz''.2]

theorem snd_tsub_cast (a b : ℕ) : ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a:ℝ) - (b:ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp

theorem snd_red_enc {B D : ℕ} (hD : 0 < D) (t : Tri) (w v : ℝ)
    (hz : |((2:ℝ)^B)^2 * w - ((t.1:ℝ) - (t.2.1:ℝ))| ≤ (t.2.2:ℝ))
    (hv : v * (2:ℝ)^B = ((2:ℝ)^B)^2 * w / (D:ℝ)) :
    Enc B (red D t) v := by
  have h1 := snd_div_enc hD t.1 t.2.1 t.2.2 _ hz
  unfold Enc red
  simp only
  rw [snd_tsub_cast, hv]
  push_cast
  exact h1

theorem snd_init_enc {B H : ℕ} (hH : 0 < H) {t : Tri} {x : ℝ} (hx : Enc B t x) :
    Enc B (t.1/H, t.2.1/H, t.2.2/H+2) (x / (H:ℝ)) := by
  unfold Enc at hx ⊢
  have h1 := snd_div_enc hH t.1 t.2.1 t.2.2 _ hx
  have e : x / (H:ℝ) * (2:ℝ)^B = x * (2:ℝ)^B / (H:ℝ) := by ring
  simp only
  rw [e]
  push_cast
  exact h1

theorem snd_abs_bound {B : ℕ} {t : Tri} {x : ℝ} {M : ℕ} (hx : Enc B t x)
    (hM : t.1 + t.2.1 + t.2.2 ≤ M * 2^B) : |x| ≤ (M:ℝ) := by
  have hS : (0:ℝ) < (2:ℝ)^B := by positivity
  have hM' : (t.1:ℝ) + (t.2.1:ℝ) + (t.2.2:ℝ) ≤ (M:ℝ) * (2:ℝ)^B := by exact_mod_cast hM
  have hx' := abs_le.mp hx
  have h1 := Nat.cast_nonneg (α := ℝ) t.1
  have h2 := Nat.cast_nonneg (α := ℝ) t.2.1
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hS
    linarith [hx'.1]
  · apply le_of_mul_le_mul_right _ hS
    linarith [hx'.2]

theorem snd_sums_sound (B : ℕ) (f : ℕ → ℝ) :
    ∀ (l : List Tri) (i p n e dp dn de : ℕ), snd_RE B f l → l.length - 1 = i →
      |(2:ℝ)^B * (∑ j ∈ Finset.range l.length, f j) + ((p:ℝ) - (n:ℝ))
          - (((sums l i p n e dp dn de).1.1:ℝ) - ((sums l i p n e dp dn de).1.2.1:ℝ))|
        ≤ ((sums l i p n e dp dn de).1.2.2:ℝ) - (e:ℝ) ∧
      |(2:ℝ)^B * (∑ j ∈ Finset.range l.length, (j:ℝ) * f j) + ((dp:ℝ) - (dn:ℝ))
          - (((sums l i p n e dp dn de).2.1:ℝ) - ((sums l i p n e dp dn de).2.2.1:ℝ))|
        ≤ ((sums l i p n e dp dn de).2.2.2:ℝ) - (de:ℝ) := by
  intro l
  induction l with
  | nil =>
    intro i p n e dp dn de _ _
    simp [sums]
  | cons x xs ih =>
    intro i p n e dp dn de hl hi
    have hl' := snd_RE_cons.mp hl
    have hi' : xs.length = i := by simpa using hi
    obtain ⟨h1, h2⟩ := ih (i-1) (p+x.1) (n+x.2.1) (e+x.2.2) (dp+i*x.1) (dn+i*x.2.1)
      (de+i*x.2.2) hl'.2 (by rw [hi'])
    have hx : |f i * (2:ℝ)^B - ((x.1:ℝ) - (x.2.1:ℝ))| ≤ (x.2.2:ℝ) := by
      have h0 := hl'.1
      rw [hi'] at h0
      exact h0
    rw [sums, List.length_cons, Finset.sum_range_succ, Finset.sum_range_succ, hi']
    rw [hi'] at h1 h2
    generalize sums xs (i-1) (p+x.1) (n+x.2.1) (e+x.2.2) (dp+i*x.1) (dn+i*x.2.1)
      (de+i*x.2.2) = r at h1 h2 ⊢
    push_cast at h1 h2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have hx' := abs_le.mp hx
    have hi0 : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
    have hm1 := mul_le_mul_of_nonneg_left hx'.1 hi0
    have hm2 := mul_le_mul_of_nonneg_left hx'.2 hi0
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [h1'.1, hx'.1, hx'.2]
    · linarith [h1'.2, hx'.1, hx'.2]
    · linarith [h2'.1]
    · linarith [h2'.2]

theorem snd_tl_bound {B H A N : ℕ} (hA : 0 < A) (hAH : 2 * A ≤ H) :
    (2:ℝ)^B * tailR A H N
      ≤ (((2^B*A^(N+2)*((N+1)*H-N*A)*H*H) / (H^(N+1)*(H-A)^2) + 1 : ℕ) : ℝ) := by
  have hAH' : A ≤ H := by omega
  have hHA : 0 < H - A := by omega
  have hH : 0 < H := by omega
  have hden : 0 < H^(N+1)*(H-A)^2 := by positivity
  have h1 := snd_div_hi (2^B*A^(N+2)*((N+1)*H-N*A)*H*H) (H^(N+1)*(H-A)^2) hden
  have hNA : N * A ≤ (N+1) * H := by nlinarith
  have hH0 : (H:ℝ) ≠ 0 := by positivity
  have hHA0 : (H:ℝ) - (A:ℝ) ≠ 0 := by
    have : (A:ℝ) < (H:ℝ) := by exact_mod_cast (by omega : A < H)
    linarith
  have e1 : (1 - (A:ℝ)/(H:ℝ)) = ((H:ℝ) - (A:ℝ)) / (H:ℝ) := by field_simp
  have e : (2:ℝ)^B * tailR A H N
      = ((2^B*A^(N+2)*((N+1)*H-N*A)*H*H : ℕ) : ℝ) / ((H^(N+1)*(H-A)^2 : ℕ) : ℝ) := by
    unfold tailR
    rw [e1, div_pow]
    push_cast [Nat.cast_sub hNA, Nat.cast_sub hAH']
    field_simp
    ring
  rw [e]
  push_cast at h1 ⊢
  linarith

theorem snd_out_sound {B H A N tl : ℕ} (htl : (2:ℝ)^B * tailR A H N ≤ (tl:ℝ))
    (f : ℕ → ℝ) (l : List Tri) (hl : snd_RE B f l) (hlen : l.length = N + 1) (y y1 : ℝ)
    (hy : |y - ∑ k ∈ Finset.range (N+1), f k| ≤ tailR A H N)
    (hy1 : |y1 - (H:ℝ) * ∑ k ∈ Finset.range (N+1), (k:ℝ) * f k| ≤ tailR A H N) :
    Enc B (outp H tl (sums l N 0 0 0 0 0 0)).1 y ∧
    Enc B (outp H tl (sums l N 0 0 0 0 0 0)).2 y1 := by
  obtain ⟨h1, h2⟩ := snd_sums_sound B f l N 0 0 0 0 0 0 hl (by rw [hlen]; rfl)
  rw [hlen] at h1 h2
  generalize sums l N 0 0 0 0 0 0 = s at h1 h2 ⊢
  obtain ⟨⟨sp, sn, se⟩, ⟨dp, dn, de⟩⟩ := s
  simp only [Nat.cast_zero, sub_zero, add_zero] at h1 h2
  have hS : (0:ℝ) < (2:ℝ)^B := by positivity
  have hH0 : (0:ℝ) ≤ (H:ℝ) := Nat.cast_nonneg H
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hy' := abs_le.mp hy
  have hy1' := abs_le.mp hy1
  have a1 := mul_le_mul_of_nonneg_left hy'.1 hS.le
  have a2 := mul_le_mul_of_nonneg_left hy'.2 hS.le
  have b1 := mul_le_mul_of_nonneg_left hy1'.1 hS.le
  have b2 := mul_le_mul_of_nonneg_left hy1'.2 hS.le
  have c1 := mul_le_mul_of_nonneg_left h2'.1 hH0
  have c2 := mul_le_mul_of_nonneg_left h2'.2 hH0
  unfold Enc outp
  simp only
  constructor
  · rw [snd_tsub_cast]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · have e : (((H * (dp - dn) : ℕ) : ℝ)) - ((H * (dn - dp) : ℕ) : ℝ)
        = (H:ℝ) * ((dp:ℝ) - (dn:ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, ← mul_sub, snd_tsub_cast]
    rw [e]
    push_cast
    rw [abs_le]
    constructor <;> linarith

theorem snd_coefs_sound {B H : ℕ} (hH : 0 < H) {u0 u1 v0 v1 : ℝ} {α β γ : ℕ → ℝ}
    (hc : IsCoef (H:ℝ) u0 u1 v0 v1 α β γ) :
    ∀ (m k : ℕ) (ar br cr : List Tri),
      snd_RE B α ar → ar.length = k + 2 → snd_RE B β br → br.length = k + 2 →
      snd_RE B γ cr → cr.length = k →
      snd_RE B α (coefs (2^B) (H*H) m k ar br cr).1 ∧
      (coefs (2^B) (H*H) m k ar br cr).1.length = k + m + 2 ∧
      snd_RE B β (coefs (2^B) (H*H) m k ar br cr).2 ∧
      (coefs (2^B) (H*H) m k ar br cr).2.length = k + m + 2 := by
  intro m
  induction m with
  | zero =>
    intro k ar br cr ha hal hb hbl _ _
    rw [coefs]
    exact ⟨ha, hal, hb, hbl⟩
  | succ m ih =>
    intro k ar br cr ha hal hb hbl hcr hcl
    have hH' : (0:ℝ) < (H:ℝ) := by exact_mod_cast hH
    have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
    have hS : (0:ℝ) < (2:ℝ)^B := by positivity
    have hat : snd_RE B α ar.tail := snd_RE_tail ha
    have hatl : ar.tail.length = k + 1 := by rw [List.length_tail, hal]; rfl
    have hbt : snd_RE B β br.tail := snd_RE_tail hb
    have hbtl : br.tail.length = k + 1 := by rw [List.length_tail, hbl]; rfl
    have hbf : snd_FE B β br.tail.reverse := snd_RE_reverse B β _ hbt
    have hbfl : br.tail.reverse.length = k + 1 := by rw [List.length_reverse, hbtl]
    have haf : snd_FE B α ar.tail.reverse := snd_RE_reverse B α _ hat
    have hafl : ar.tail.reverse.length = k + 1 := by rw [List.length_reverse, hatl]
    -- the new product coefficient
    have hg : Enc B (red (2^B) (dot ar.tail br.tail.reverse 0 0 0)) (γ k) := by
      have h1 := snd_dot_sound B α ar.tail br.tail.reverse β 0 0 0 hat hbf
        (by rw [hbfl, hatl])
      rw [hatl] at h1
      simp only [Nat.add_sub_cancel, Nat.cast_zero, sub_zero, add_zero] at h1
      rw [← hc.c k] at h1
      refine snd_red_enc (by positivity) _ (γ k) (γ k) h1 ?_
      push_cast
      field_simp
    have hcr' : snd_RE B γ (red (2^B) (dot ar.tail br.tail.reverse 0 0 0) :: cr) :=
      snd_RE_cons.mpr ⟨by rw [hcl]; exact hg, hcr⟩
    have hcrl' : (red (2^B) (dot ar.tail br.tail.reverse 0 0 0) :: cr).length = k + 1 := by
      rw [List.length_cons, hcl]
    have hD : 0 < 2^B * (H*H) * ((k+1) * (k+2)) := by positivity
    have hna : Enc B (red (2^B * (H*H) * ((k+1) * (k+2)))
        (dot (red (2^B) (dot ar.tail br.tail.reverse 0 0 0) :: cr) br.tail.reverse 0 0 0))
        (α (k+2)) := by
      have h1 := snd_dot_sound B γ _ br.tail.reverse β 0 0 0 hcr' hbf (by rw [hbfl, hcrl'])
      rw [hcrl'] at h1
      simp only [Nat.add_sub_cancel, Nat.cast_zero, sub_zero, add_zero] at h1
      refine snd_red_enc hD _ _ (α (k+2)) h1 ?_
      rw [hc.a k]
      push_cast
      field_simp
    have hnb : Enc B (red (2^B * (H*H) * ((k+1) * (k+2)))
        (dot (red (2^B) (dot ar.tail br.tail.reverse 0 0 0) :: cr) ar.tail.reverse 0 0 0))
        (β (k+2)) := by
      have h1 := snd_dot_sound B γ _ ar.tail.reverse α 0 0 0 hcr' haf (by rw [hafl, hcrl'])
      rw [hcrl'] at h1
      simp only [Nat.add_sub_cancel, Nat.cast_zero, sub_zero, add_zero] at h1
      refine snd_red_enc hD _ _ (β (k+2)) h1 ?_
      rw [hc.b k]
      push_cast
      field_simp
    obtain ⟨r1, r2, r3, r4⟩ := ih (k+1) _ _ _
      (snd_RE_cons.mpr ⟨by rw [hal]; exact hna, ha⟩) (by rw [List.length_cons, hal])
      (snd_RE_cons.mpr ⟨by rw [hbl]; exact hnb, hb⟩) (by rw [List.length_cons, hbl])
      hcr' hcrl'
    rw [coefs]
    exact ⟨r1, r2.trans (by omega), r3, r4.trans (by omega)⟩

theorem stepI_sound {B H A N : ℕ} {st st' : St} {u0 u1 v0 v1 : ℝ}
    (h : stepI B H A N st = some st') (henc : EncSt B st (u0, u1, v0, v1)) :
    0 < A ∧ 2 * A ≤ H ∧ |u0| ≤ (A:ℝ) ∧ |v0| ≤ (A:ℝ) ∧ |u1| ≤ (A:ℝ)^2 ∧ |v1| ≤ (A:ℝ)^2 ∧
    ∀ α β γ : ℕ → ℝ, IsCoef (H:ℝ) u0 u1 v0 v1 α β γ →
      ∀ yu yu1 yv yv1 : ℝ,
        |yu - ∑ k ∈ Finset.range (N+1), α k| ≤ tailR A H N →
        |yu1 - (H:ℝ) * ∑ k ∈ Finset.range (N+1), (k:ℝ) * α k| ≤ tailR A H N →
        |yv - ∑ k ∈ Finset.range (N+1), β k| ≤ tailR A H N →
        |yv1 - (H:ℝ) * ∑ k ∈ Finset.range (N+1), (k:ℝ) * β k| ≤ tailR A H N →
        EncSt B st' (yu, yu1, yv, yv1) := by
  have hu : Enc B st.1 u0 := henc.1
  have hdu : Enc B st.2.1 u1 := henc.2.1
  have hv : Enc B st.2.2.1 v0 := henc.2.2.1
  have hdv : Enc B st.2.2.2 v1 := henc.2.2.2
  simp only [stepI] at h
  split at h
  · rename_i hc
    obtain ⟨hcu, hcv, hcdu, hcdv, hAH, hA, hN⟩ := hc
    have hst := Option.some.inj h
    have hH : 0 < H := by omega
    have hsq : ((A * A : ℕ) : ℝ) = (A:ℝ)^2 := by push_cast; ring
    refine ⟨hA, hAH, snd_abs_bound hu hcu, snd_abs_bound hv hcv, ?_, ?_, ?_⟩
    · rw [← hsq]; exact snd_abs_bound hdu hcdu
    · rw [← hsq]; exact snd_abs_bound hdv hcdv
    · intro α β γ hco yu yu1 yv yv1 hyu hyu1 hyv hyv1
      have hα1 : Enc B (st.2.1.1/H, st.2.1.2.1/H, st.2.1.2.2/H+2) (α 1) := by
        rw [hco.a1]; exact snd_init_enc hH hdu
      have hβ1 : Enc B (st.2.2.2.1/H, st.2.2.2.2.1/H, st.2.2.2.2.2/H+2) (β 1) := by
        rw [hco.b1]; exact snd_init_enc hH hdv
      have hα0 : Enc B st.1 (α 0) := by rw [hco.a0]; exact hu
      have hβ0 : Enc B st.2.2.1 (β 0) := by rw [hco.b0]; exact hv
      obtain ⟨r1, r2, r3, r4⟩ := snd_coefs_sound (B := B) hH hco (N-1) 0
        [(st.2.1.1/H, st.2.1.2.1/H, st.2.1.2.2/H+2), st.1]
        [(st.2.2.2.1/H, st.2.2.2.2.1/H, st.2.2.2.2.2/H+2), st.2.2.1] []
        (snd_RE_cons.mpr ⟨hα1, snd_RE_cons.mpr ⟨hα0, snd_RE_nil⟩⟩) rfl
        (snd_RE_cons.mpr ⟨hβ1, snd_RE_cons.mpr ⟨hβ0, snd_RE_nil⟩⟩) rfl
        snd_RE_nil rfl
      have htl := snd_tl_bound (B := B) (N := N) hA hAH
      have o1 := snd_out_sound htl α _ r1 (by rw [r2]; omega) yu yu1 hyu hyu1
      have o2 := snd_out_sound htl β _ r3 (by rw [r4]; omega) yv yv1 hyv hyv1
      rw [← hst]
      unfold EncSt
      exact ⟨o1.1, o1.2, o2.1, o2.2⟩
  · cases h

end

end GeoShootAux
