import Conjectures.TriangleLogSaving.Eg05.Box

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M W L k j : ℕ} [NeZero L] [NeZero k] [NeZero j] {U V : Box}

def Fourier.kernel (S : Finset (ZMod L)) (z : ℤ) : ℂ :=
  (∑ t ∈ S, wave t z)/L

def Fourier.pull (k : ℕ) [NeZero k] (S : Finset (ZMod L)) :=
  (univ : Finset (ZMod (k*L))).filter fun t => reduce t ∈ S

lemma Fourier.kernel_pull (S : Finset (ZMod L)) (z : ℤ) :
    kernel (pull k S) ((k:ℤ)*z) = kernel S z := by
  have h := average_reduce (K:=k) (fun u => if u ∈ S then wave u z else 0)
  simpa only [kernel,pull,Fintype.expect_eq_sum_div_card,ZMod.card,reduce_wave,
    ← sum_filter,filter_mem_eq_inter,univ_inter] using h

omit [NeZero k] in
def Divides (k : ℕ) (x : Seed) := (k:ℤ) ∣ (lift x).P ∧ (k:ℤ) ∣ (lift x).Q

def labelX (k : ℕ) (x : Seed) := (lift x).P / (k:ℤ)
def labelY (k : ℕ) (x : Seed) := -((lift x).Q / (k:ℤ))

def entry (k j : ℕ) (D : Finset (ZMod L)) (p : Seed × Seed) : ℂ :=
  shared p * kernel D (labelX k p.1 - labelX j p.2) *
    kernel D (labelY k p.1 - labelY j p.2)

def corr (S T : Finset Seed) (k j : ℕ) (D : Finset (ZMod L)) : ℂ :=
  ∑ p ∈ clash S T, entry k j D p

lemma Side.cut_kernel (U : Side) (k j : ℕ) (S : Finset (ZMod L)) (H : ℤ) (x : Twin) :
    U.cut k j S H x =
      ∑ u ∈ U.vecs, wtx x * wtv u * kernel S (line k j x u H) := by
  unfold cut kernel
  rw [sum_comm,Finset.sum_div,mul_sum]
  exact sum_congr rfl fun u _ => by rw [← mul_sum]; ring

omit [NeZero k] [NeZero j] in
lemma duet_lines (p : Ticket) (i j : ℕ) :
    (line i j p.1.1 p.2.1 (joined i j p.1.1 p.1.2) =
        (i:ℤ)*(lift (duet p).1).P - (j:ℤ)*(lift (duet p).2).P) ∧
    (line i j p.1.2 p.2.2 (joined i j p.1.1 p.1.2) =
        (j:ℤ)*(lift (duet p).2).Q - (i:ℤ)*(lift (duet p).1).Q) := by
  simp only [duet,lift,Oct.map,plant,line,joined,drift,prod2,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,
    Nat.cast_mul]
  constructor <;> ring

lemma duet_weight (p : Ticket) :
    (shared (duet p) : ℂ) = wtx p.1.1*wtv p.2.1*(wtx p.1.2*wtv p.2.2) := by
  simp only [shared,weight,load,mass3,mass2,mass,duet,plant,stem,twig,wtx,wtv,wt2,wt,
    Complex.ofReal_mul]
  ring

lemma entry_eq (D : Finset (ZMod L)) (p : Ticket)
    (hx : Divides k (duet p).1) (hy : Divides j (duet p).2) :
    entry k j D (duet p) =
      wtx p.1.1*wtv p.2.1 * kernel (Fourier.pull (j*k) D)
        (line j k p.1.1 p.2.1 (joined j k p.1.1 p.1.2)) *
      (wtx p.1.2*wtv p.2.2 * kernel (Fourier.pull (j*k) D)
        (line j k p.1.2 p.2.2 (joined j k p.1.1 p.1.2))) := by
  rw [entry,(duet_lines p j k).1,(duet_lines p j k).2,duet_weight,
    ← kernel_pull (k:=j*k),← kernel_pull (k:=j*k) D (labelY k _ - _)]
  have h1 : ((j*k:ℕ):ℤ)*(labelX k (duet p).1-labelX j (duet p).2) =
      (j:ℤ)*(lift (duet p).1).P - k*(lift (duet p).2).P := by
    unfold labelX
    rw [Nat.cast_mul,mul_sub,mul_assoc,mul_comm (j:ℤ) (k:ℤ),mul_assoc,Int.mul_ediv_cancel' hx.1,
      Int.mul_ediv_cancel' hy.1]
  have h2 : ((j*k:ℕ):ℤ)*(labelY k (duet p).1-labelY j (duet p).2) =
      (k:ℤ)*(lift (duet p).2).Q - j*(lift (duet p).1).Q := by
    unfold labelY
    rw [neg_sub_neg,Nat.cast_mul,mul_sub,mul_assoc (j:ℤ) _ ((lift (duet p).1).Q / _),
      mul_comm (j:ℤ) (k:ℤ),mul_assoc,Int.mul_ediv_cancel' hx.2,Int.mul_ediv_cancel' hy.2]
  rw [h1,h2]
  ring

lemma corr_eq (D : Finset (ZMod L)) (hx : ∀ x ∈ U.points, Divides k x)
    (hy : ∀ y ∈ V.points, Divides j y) :
    corr U.points V.points k j D = paired (U.lhs V) (U.rhs V) j k
      ((U.lhs V).cut j k (Fourier.pull (j*k) D)) ((U.rhs V).cut j k (Fourier.pull (j*k) D)) := by
  rw [corr,U.sum_clash V]
  refine sum_congr rfl fun x hx' => sum_congr rfl fun y hy' => ?_
  rw [pairVal,Side.cut_kernel,Side.cut_kernel,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have h : ((x,y),u,v) ∈ U.tickets V :=
    mem_product.mpr ⟨mem_product.mpr ⟨hx',hy'⟩,mem_product.mpr ⟨hu,hv⟩⟩
  obtain ⟨⟨h1,h2⟩,_⟩ := mem_clash.mp (duet_mem.mpr h)
  exact entry_eq D _ (hx _ h1) (hy _ h2)

lemma corr_variance (s : Scale M W) (r : Room M L) (p : PairSize W j k)
    (a : Valid (U.lhs V) M W) (b : Valid (U.rhs V) M W)
    (hx : ∀ x ∈ U.points, Divides k x) (hy : ∀ y ∈ V.points, Divides j y) :
    ‖corr U.points V.points k j (univ : Finset (ZMod L)) -
      corr U.points V.points k j (front M W L)‖ ≤
      4*diagonal (U.lhs V) (U.rhs V) j k + (M:ℝ)^8/W^100 := by
  have hk : j*k ≤ W^2 := (Nat.mul_le_mul p.al p.bl).trans_eq (sq _).symm
  have ht := s.thresholds hk r p
  have he : Fourier.pull (j*k) (univ : Finset (ZMod L)) = univ := by simp [Fourier.pull]
  rw [corr_eq _ hx hy,corr_eq _ hx hy,he]
  have h0 : paired (U.lhs V) (U.rhs V) j k
      ((U.lhs V).cut j k (univ : Finset (ZMod (j*k*L))))
      ((U.rhs V).cut j k (univ : Finset (ZMod (j*k*L)))) =
      paired (U.lhs V) (U.rhs V) j k ((U.lhs V).full j k) ((U.rhs V).full j k) := by
    refine sum_congr rfl fun x hx' => sum_congr rfl fun y hy' => ?_
    have hh := a.joined_size b s.toSpan p hx' hy'
    rw [pairVal,pairVal,a.cut_all s.toSpan p ht.room.big hx' hh,
      b.cut_all s.toSpan p ht.room.big hy' hh]
  rw [h0]
  exact ht.projected a b

end EG05
end
