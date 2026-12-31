import Conjectures.TriangleLogSaving.Eg05.GateSize

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L k : ℕ} [NeZero L] {B : Oct Segment}
  {o : Seat} {T U : Finset ℕ} {a : Core} {p : Twin} {i j : ℕ}

def Oct.panels (B : Oct Segment) := B.box.left.base ×ˢ B.box.right.base

def panelMass (p : Twin) := mass2 p.1 * mass2 p.2

lemma panelMass_nonneg (p : Twin) : 0 ≤ panelMass p :=
  mul_nonneg (mass2_nonneg _) (mass2_nonneg _)

lemma panel_load (p : Twin) (i j : ℕ) :
    (load ((p.1,i),(p.2,j)):ℂ) = (panelMass p:ℂ) * (wt i * wt j) := by
  simp only [load,mass3,panelMass,Complex.ofReal_mul,wt,mass]
  ring

def Suitable (I : Segment) (M W : ℕ) := ∃ A, Lane I M W A

structure Window (B : Oct Segment) (M W : ℕ) : Prop where
  a : Suitable B.a M W
  b : Suitable B.b M W
  c : Suitable B.c M W
  d : Suitable B.d M W
  e : Suitable B.e M W
  f : Suitable B.f M W
  g : Suitable B.g M W
  h : Suitable B.h M W

lemma Shape.window (h : Shape B M W A F D E) : Window B M W :=
  ⟨⟨_,h.a⟩,⟨_,h.b⟩,⟨_,h.c⟩,⟨_,h.d⟩,⟨_,h.e⟩,⟨_,h.f⟩,⟨_,h.g⟩,⟨_,h.h⟩⟩

lemma Window.order (h : Window B M W) (o : Seat) : Window (o.order B) M W := by
  cases o
  · exact h
  · exact ⟨h.a,h.b,h.c,h.d,h.e,h.h,h.g,h.f⟩
  · exact ⟨h.a,h.b,h.g,h.d,h.e,h.f,h.c,h.h⟩
  · exact ⟨h.a,h.b,h.g,h.d,h.e,h.h,h.c,h.f⟩

lemma Suitable.hi {I : Segment} (h : Suitable I M W) {i} (hi : i ∈ I.primes) : i ≤ M :=
  (h.choose_spec.sized hi).hi.le

lemma Suitable.total {I : Segment} (h : Suitable I M W) (r : Level M P W) :
    ∑ n ∈ I.primes, mass n ≤ 3*(M:ℝ) := by
  obtain ⟨A,h⟩ := h
  have he : ∑ n ∈ I.primes, mass n ≤ 3*(A:ℝ) := by
    exact h.total r
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) (by norm_num))

lemma Window.panel_bound (h : Window B M W) (r : Level M P W) :
    ∑ p ∈ B.panels, panelMass p ≤ (P:ℝ)^401 := by
  have he : (∑ p ∈ B.panels, panelMass p) =
      ((∑ d ∈ B.d.primes, mass d)*(∑ g ∈ B.g.primes, mass g)) *
      ((∑ e ∈ B.e.primes, mass e)*(∑ y ∈ B.h.primes, mass y)) := by
    simp only [Oct.panels,Oct.left,Oct.right,Oct.box,Oct.map,Band.base,panelMass,mass2,
      sum_product,← mul_sum,← sum_mul]
  rw [he]
  apply le_trans (mul_le_mul (mul_le_mul (h.d.total r) (h.g.total r)
    (sum_nonneg fun _ _ => mass_nonneg _) (by positivity))
    (mul_le_mul (h.e.total r) (h.h.total r) (sum_nonneg fun _ _ => mass_nonneg _)
      (by positivity)) (mul_nonneg (sum_nonneg fun _ _ => mass_nonneg _)
        (sum_nonneg fun _ _ => mass_nonneg _)) (by positivity))
  rw [r.eq]
  convert r.grow (show 400 < 401 by decide) (show (81:ℝ) ≤ 100 by norm_num) using 1 <;> ring

lemma mem_panel_cell (ha : a ∈ B.box.nodes) (hp : p ∈ B.panels)
    (hi : i ∈ B.f.primes) (hj : j ∈ B.c.primes) : cell a p i j ∈ B.box.points :=
  Oct.points_mem.mpr ⟨ha,mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp).1,hi⟩,
    mem_product.mpr ⟨(mem_product.mp hp).2,hj⟩⟩⟩

lemma Seat.cell_mem (ha : a ∈ B.box.nodes) (hp : p ∈ (o.order B).panels)
    (hi : i ∈ (o.order B).f.primes) (hj : j ∈ (o.order B).c.primes) :
    o.order (cell a p i j) ∈ B.box.points := by
  have ha' : a ∈ (o.order B).box.nodes := by cases o <;> exact ha
  have hc := mem_panel_cell ha' hp hi hj
  have hd : o.order (cell a p i j) ∈ (o.order ((o.order B).box)).points :=
    (o.order_mem _ _).mpr hc
  cases o <;> exact hd

lemma Seat.sum_order (o : Seat) (B : Oct Segment) (f : Piece → ℂ) :
    (∑ p ∈ B.box.pieces, f p) = ∑ p ∈ (o.order B).box.pieces, f (o.reorder p) := by
  have he : (o.order B).box = o.order B.box := (o.order_map B Segment.primes).symm
  rw [he]
  apply sum_bij (fun p _ => o.reorder p)
  · exact fun p hp => (o.reorder_mem _ _).mpr hp
  · intro p _ q _ e
    exact Function.LeftInverse.injective (show Function.LeftInverse o.reorder o.reorder
      from o.reorder_reorder) e
  · exact fun p hp => ⟨o.reorder p,(o.reorder_mem _ _).mp (by rw [o.reorder_reorder]; exact hp),
      o.reorder_reorder p⟩
  · exact fun p _ => by rw [o.reorder_reorder]

lemma panel_sum (B : Oct Segment) (f : Piece → ℂ) :
    ∑ p ∈ B.box.pieces, f p = ∑ p ∈ B.panels, ∑ i ∈ B.f.primes, ∑ j ∈ B.c.primes,
      f ((p.1,i),(p.2,j)) := by
  rw [Oct.pieces,Oct.panels,Band.terms,Band.terms,sum_product,sum_product,
    sum_product (s:=B.box.left.base) (t:=B.box.right.base)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm (s:=B.box.right.base)]
  exact sum_congr rfl fun i _ => by rw [sum_product] <;> rfl

lemma Seat.raw_order (o : Seat) (B : Oct Segment) (a : Core) (k : ℕ) (f : Mark) (t : Tone L) :
    raw B a k f t = ∑ p ∈ (o.order B).panels, (panelMass p:ℂ) *
      ∑ i ∈ (o.order B).f.primes, ∑ j ∈ (o.order B).c.primes,
        wt i * wt j * f k (o.order (cell a p i j)) * pulse t (o.order (cell a p i j)) := by
  rw [raw,o.sum_order B,panel_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [o.reorder_load,o.redo,Complex.ofReal_mul,panel_load p i j]
  unfold cell
  ring

def Seat.spin (o : Seat) (a : Core) (p : Twin) (t : Tone L) (i j : ℕ) :=
  pulse t (o.order (cell a p i j))

lemma Seat.raw_mark (o : Seat) (B : Oct Segment) (a : Core) (k : ℕ) (T U : Finset ℕ)
    (t : Tone L) :
    raw B a k (o.mark T U) t =
      ∑ p ∈ (o.order B).panels, (panelMass p:ℂ) *
        matrixMean (o.order B).f (o.order B).c (o.firstGate T a p) (o.secondGate U a p)
          (o.spin a p t) := by
  rw [o.raw_order]
  simp only [Seat.mark_eq,matrixMean,Seat.spin]

lemma Seat.raw_plain (o : Seat) (B : Oct Segment) (a : Core) (k : ℕ) (t : Tone L) :
    raw B a k plain t = ∑ p ∈ (o.order B).panels, (panelMass p:ℂ) *
      matrixMean (o.order B).f (o.order B).c (fun _ => 1) (fun _ => 1) (o.spin a p t) := by
  rw [o.raw_order]
  simp only [plain,matrixMean,Seat.spin,mul_one]

end EG05
end
