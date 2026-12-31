import Conjectures.TriangleLogSaving.Eg05.Seat

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

variable {M P W i j k n t q : ℕ} {T U : Finset ℕ} {A B : ℤ} {V : Box} {x : Seed}

lemma Valid.product_neq {A : Side} (h : Valid A M W) {b f d g : ℕ}
    (hb : b ∈ A.B) (hf : f ∈ A.U.F) (hd : d ∈ A.U.D) (hg : g ∈ A.U.G)
    (J : ℤ) : (f:ℤ)*(d*g) ≠ b*J := by
  intro he
  have hv : (b:ℤ) ∣ (f:ℤ)*(d*g) := ⟨J,he⟩
  have hd' : b ∣ f*(d*g) := by exact_mod_cast hv
  have bp := (h.anchor _ hb).prime
  rcases bp.dvd_mul.mp hd' with hv|hv
  · exact h.bf b hb _ (mem_union_left _ hf)
      ((Nat.prime_dvd_prime_iff_eq bp (h.left.f _ hf).prime).mp hv)
  rcases bp.dvd_mul.mp hv with hv|hv
  · exact h.db d (mem_union_left _ hd) _ (mem_union_left _ hb)
      ((Nat.prime_dvd_prime_iff_eq bp (h.left.d _ hd).prime).mp hv).symm
  · exact h.gb g (mem_union_left _ hg) _ (mem_union_left _ hb)
      ((Nat.prime_dvd_prime_iff_eq bp (h.left.g _ hg).prime).mp hv).symm

lemma Ready.nonzero (h : Ready V M W) (hx : x ∈ V.points) :
    (lift x).P ≠ 0 ∧ (lift x).Q ≠ 0 := by
  obtain ⟨a,b,c,d,e,f,g,hx'⟩ := Oct.mem_points.mp hx
  exact ⟨sub_ne_zero.mpr (h.lhs.product_neq (mem_inter.mpr ⟨b,b⟩) f d g _),
    sub_ne_zero.mpr (h.rhs.product_neq (mem_inter.mpr ⟨a,a⟩) c e hx' _).symm⟩

lemma Layer.labels_le (h : Layer x M W) (r : Level M P W) :
    (lift x).P.natAbs ≤ P^600 ∧ (lift x).Q.natAbs ≤ P^600 := by
  have hx : (lift x).X.natAbs ≤ M^2 := by
    rw [Oct.X,Int.natAbs_mul,sq]
    exact Nat.mul_le_mul (by simpa [lift,Oct.map] using h.d.hi.le) (by simpa [lift,Oct.map] using h.g.hi.le)
  have hy : (lift x).Y.natAbs ≤ M^2 := by
    rw [Oct.Y,Int.natAbs_mul,sq]
    exact Nat.mul_le_mul (by simpa [lift,Oct.map] using h.e.hi.le) (by simpa [lift,Oct.map] using h.h.hi.le)
  have hz : ((lift x).e*(lift x).d).natAbs ≤ M^2 := by
    rw [Int.natAbs_mul,sq]
    exact Nat.mul_le_mul (by simpa [lift,Oct.map] using h.e.hi.le) (by simpa [lift,Oct.map] using h.d.hi.le)
  have hj : (lift x).J.natAbs ≤ 3*M^2 := by
    rw [Oct.J]
    exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add ((Int.natAbs_add_le _ _).trans
      (Nat.add_le_add hx hy)) hz).trans_eq (by ring))
  have h0 : M*M^2 + M*(3*M^2) ≤ P^600 := by
    rw [r.sized]
    have hp : 4 ≤ P := by have := r.wideP; omega
    exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right (P^300) hp).trans
      ((pow_succ' P 300).symm.le.trans (Nat.pow_le_pow_right r.ppos (by decide))))
  rw [Oct.P,Oct.Q]
  constructor
  · refine (Int.natAbs_sub_le _ _).trans (le_trans ?_ h0)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (by simpa [lift,Oct.map] using h.f.hi.le) hx)
      (Nat.mul_le_mul (by simpa [lift,Oct.map] using h.b.hi.le) hj)
  · refine (Int.natAbs_sub_le _ _).trans (le_trans ?_ h0)
    rw [add_comm,Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (by simpa [lift,Oct.map] using h.c.hi.le) hy)
      (Nat.mul_le_mul (by simpa [lift,Oct.map] using h.a.hi.le) hj)

lemma Sieve.gate_signed (s : Sieve T P) (r : Level M P W)
    {z : ℤ} (hz : z ≠ 0) (hu : z.natAbs ≤ P^600) (he : A*n-B = z ∨ A*n-B = -z) :
    gate T A B n ≤ 10000 := by
  apply s.gate_le r.p2
  · rcases he with he|he <;> rw [he] <;> simp [hz]
  · rcases he with he|he <;> simpa only [he,Int.natAbs_neg] using hu

namespace Seat

variable {o : Seat} {a : Core} {p : Twin}

lemma first_le (s : Sieve T P) (r : Level M P W) (h : Ready (o.turn V) M W)
    (hx : o.order (cell a p i j) ∈ V.points) :
    o.firstGate T a p i ≤ 10000 := by
  have he := (o.turn_mem _ _).mpr hx
  exact s.gate_signed r (h.nonzero he).1 ((h.layer he).labels_le r).1 (o.signs a p i j).1

lemma second_le (s : Sieve T P) (r : Level M P W) (h : Ready (o.turn V) M W)
    (hx : o.order (cell a p i j) ∈ V.points) :
    o.secondGate T a p j ≤ 10000 := by
  have he := (o.turn_mem _ _).mpr hx
  exact s.gate_signed r (h.nonzero he).2 ((h.layer he).labels_le r).2 (o.signs a p i j).2

lemma mark_le (s : Sieve T P) (g : Sieve U P) (r : Level M P W) (h : Ready (o.turn V) M W)
    (hx : x ∈ V.points) : o.mark T U k x ≤ 100000000 := by
  let y := o.order x
  have eq : o.order (cell (stem y) (head y) y.f y.c) = x := o.order_order x
  have he : o.order (cell (stem y) (head y) y.f y.c) ∈ V.points := eq.symm ▸ hx
  rw [← eq,o.mark_eq]
  exact (mul_le_mul (first_le s r h he) (second_le g r h he) (gate_nonneg _ _ _ _)
    (by norm_num)).trans (by norm_num)

lemma mark_bounded (s : Sieve T P) (g : Sieve U P) (r : Level M P W)
    (h : Ready (o.turn V) M W) (J : Finset ℕ) :
    Bounded V J (o.mark T U) 100000000 :=
  ⟨by norm_num,fun _ _ _ _ => o.mark_nonneg _ _ _ _,
    fun _ _ _ hx => mark_le s g r h (mem_eligible.mp hx).1⟩

lemma order_layer (o : Seat) (h : Layer x M W) : Layer (o.order x) M W := by
  cases o
  · exact h
  · exact ⟨h.a,h.b,h.c,h.d,h.e,h.h,h.g,h.f⟩
  · exact ⟨h.a,h.b,h.g,h.d,h.e,h.f,h.c,h.h⟩
  · exact ⟨h.a,h.b,h.g,h.d,h.e,h.h,h.c,h.f⟩

lemma turn_layer (o : Seat) (h : Layer x M W) : Layer (o.turn x) M W := by
  cases o
  · exact h
  · exact ⟨h.c,h.d,h.a,h.b,h.g,h.h,h.e,h.f⟩
  · exact ⟨h.e,h.f,h.g,h.h,h.a,h.b,h.c,h.d⟩
  · exact ⟨h.g,h.h,h.e,h.f,h.c,h.d,h.a,h.b⟩

lemma small_unit (s : Sieve T P) (r : Level M P W) (ht : t ∈ T)
    (hn : Sized M W n) : IsUnit (n:ZMod t) := by
  have hh := (s.short _ ht).trans_lt
    ((Nat.pow_le_pow_right r.ppos (by decide : 26 ≤ 99)).trans_lt (r.small hn.lo))
  exact (ZMod.isUnit_iff_coprime n t).mpr
    (hn.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (s.pos ht) hh))

lemma one_unit (o : Seat) (s : Sieve T P) (r : Level M P W) (ht : t ∈ T)
    (h : Layer (cell a p i j) M W) :
    (UnitAt t (o.lines a p).1.1 ∨ UnitAt t (o.lines a p).1.2) ∧
    (UnitAt t (o.lines a p).2.1 ∨ UnitAt t (o.lines a p).2.2) := by
  have ha : IsUnit (a.1:ZMod t) := small_unit s r ht h.a
  have hb : IsUnit (a.2:ZMod t) := small_unit s r ht h.b
  have hd : IsUnit (p.1.1:ZMod t) := small_unit s r ht h.d
  have hg : IsUnit (p.1.2:ZMod t) := small_unit s r ht h.g
  have he : IsUnit (p.2.1:ZMod t) := small_unit s r ht h.e
  have hh : IsUnit (p.2.2:ZMod t) := small_unit s r ht h.h
  cases o <;> simp only [lines,UnitAt,Int.cast_mul,Int.cast_natCast]
  · exact ⟨Or.inl (hd.mul hg), Or.inl (he.mul hh)⟩
  · exact ⟨Or.inl (hb.mul he), Or.inr ((ha.mul hg).mul hh)⟩
  · exact ⟨Or.inr ((hb.mul hh).mul hg), Or.inl (ha.mul hd)⟩
  · exact ⟨Or.inr ((ha.mul hh).mul hd), Or.inr ((hb.mul hg).mul he)⟩

lemma gate_hit (o : Seat) (s : Sieve T P) (g : Sieve U P) (r : Level M P W)
    (h : Layer (cell a p i j) M W) (k : ℕ)
    (hx : ∃ t ∈ T, (t:ℤ) ∣ (lift (o.turn (o.order (cell a p i j)))).P)
    (hy : ∃ t ∈ U, (t:ℤ) ∣ (lift (o.turn (o.order (cell a p i j)))).Q) :
    1 ≤ o.mark T U k (o.order (cell a p i j)) := by
  obtain ⟨m,hm,hx⟩ := hx
  obtain ⟨n,hn,hy⟩ := hy
  have hx' : (m:ℤ) ∣ o.seatX a p i := by
    rcases (o.signs a p i j).1 with he|he
    · rwa [he]
    · rwa [he,dvd_neg]
  have hy' : (n:ℤ) ∣ o.seatY a p j := by
    rcases (o.signs a p i j).2 with he|he
    · rwa [he]
    · rwa [he,dvd_neg]
  rw [mark_eq]
  exact one_le_mul_of_one_le_of_one_le
    (gate_lower hm (small_unit s r hm h.f) (o.one_unit s r hm h).1 hx')
    (gate_lower hn (small_unit g r hn h.c) (o.one_unit g r hn h).2 hy')

lemma mark_hit (o : Seat) (s : Sieve T P) (g : Sieve U P) (r : Level M P W)
    (h : Layer x M W) (k : ℕ)
    (hx : ∃ t ∈ T, (t:ℤ) ∣ (lift (o.turn x)).P)
    (hy : ∃ t ∈ U, (t:ℤ) ∣ (lift (o.turn x)).Q) :
    1 ≤ o.mark T U k x := by
  let y := o.order x
  have hc : Layer (cell (stem y) (head y) y.f y.c) M W := o.order_layer h
  have he : o.order (cell (stem y) (head y) y.f y.c) = x := o.order_order x
  apply le_trans _ (le_of_eq (congrArg (o.mark T U k) he))
  exact o.gate_hit s g r hc k (by rw [he]; exact hx) (by rw [he]; exact hy)

end Seat
end EG05
end
