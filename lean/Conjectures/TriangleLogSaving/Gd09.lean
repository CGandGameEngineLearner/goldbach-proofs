import Mathlib

namespace GDnine

def pow (k z : ℕ) : ℕ := (Finset.range (k+1)).sup fun j : ℕ =>
   if (2 : ℕ)^j ≤ z then (2 : ℕ)^j else 0

structure Params where
  m : ℕ
  h : ℕ
  d : ℕ
  e : ℕ
  v : ℕ
  s : ℕ
  b : ℕ
  L : ℕ
  veven : Even v
  mv : m = 4*v
  dpos : 0 < d
  dm : d ∣ m
  em : e ∣ m
  de : 8*d ≤ e
  db : 4*d ≤ b
  bs : b < s
  sv : 2*s+1 < v
  smin : 2 ≤ s-1
  hmin : 16 ≤ h
  Leven : Even L
  hL : h < 2*L
  Lh : L+2 ≤ h

end GDnine

namespace GDnine

theorem paramSq (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left n hn]

theorem powBounds {k z : ℕ} (hz : 0 < z) (ht : z ≤ 2^k) :
    0 < pow k z ∧ pow k z ∣ 2^k ∧ pow k z ≤ z ∧ z < 2 * pow k z := by
  let f (j : ℕ) := if (2 : ℕ)^j ≤ z then (2 : ℕ)^j else 0
  have le (j : ℕ) (hj : j ≤ k) (h : 2^j ≤ z) : 2^j ≤ pow k z := by
    calc
      _ = f j := (ite_eq_left h).symm
      _ ≤ _ := Finset.le_sup (s := Finset.range (k+1)) (f := f)
        (Finset.mem_range.mpr (by omega))
  have hp : 0 < pow k z := le 0 (by omega) (by rw [pow_zero]; omega)
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (Finset.range (k+1))
    (Finset.nonempty_range_iff.mpr (by omega)) f
  change pow k z = if 2^j ≤ z then 2^j else 0 at he
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  split at he
  next h =>
    refine ⟨hp, he.symm ▸ pow_dvd_pow (2 : ℕ) hj', he.le.trans h, ?_⟩
    by_contra! hb
    have hjk : j < k := by
      by_contra! hg
      have eq : j = k := by omega
      rw [eq] at he
      omega
    have hh : 2^(j+1) ≤ z := by rw [pow_succ', ← he]; exact hb
    have he' := le (j+1) hjk hh
    rw [pow_succ', ← he] at he'
    omega
  next => omega

theorem dyadicRatio {k m n a : ℕ} (hm : m = 2^k) (ha : 0 < a) (hl : a ≤ n)
    (hu : n ≤ m*a) :
    0 < pow k (n/a) ∧ pow k (n/a) ∣ m ∧ a*pow k (n/a) ≤ n ∧ n < a*(2*pow k (n/a)) := by
  have hp : 1 ≤ n/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa only [one_mul] using hl)
  have ht : n/a ≤ m :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self n a).trans hu) ha
  obtain ⟨hp',hd,hu',hl'⟩ := powBounds hp (ht.trans hm.le)
  refine ⟨hp', hm.symm ▸ hd, (Nat.mul_le_mul_left a hu').trans (Nat.mul_div_le n a), ?_⟩
  rw [Nat.mul_comm a]
  exact (Nat.div_lt_iff_lt_mul ha).mp hl'

end GDnine

namespace GDnine

theorem paramsExist : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 16 ≤ k →
    ∃ p : Params, p.m = 2^k ∧ p.h = Nat.sqrt k ∧
    p.d = pow k (p.m*p.h / (k*k)) ∧ p.e = pow k (p.m/k) ∧
    p.m*p.h ≤ 4*k*p.s ∧ 3*k*p.s ≤ 2*(p.m*p.h) ∧
    p.m*p.h ≤ k^2*(2*p.d) ∧ p.m*p.h ≤ k^2*p.s ∧
    p.m*p.b ≤ 6*p.s^2+2*p.m ∧ 6*p.s^2 ≤ p.m*p.b+2*p.m := by
  refine ⟨256, ?_⟩
  intro k hk₀ hk₁
  let m := (2 : ℕ)^k
  let h := Nat.sqrt k
  let d := pow k (m*h / (k*k))
  let e := pow k (m/k)
  have hk : 0 < k := by omega
  have hm : 0 < m := Nat.two_pow_pos _
  have hh : 16 ≤ h := Nat.le_sqrt.mpr hk₀
  have hk16 : 16*h ≤ k := (Nat.mul_le_mul_right h hh).trans (Nat.sqrt_le k)
  have hk2 : k ≤ k*k := by simpa only [mul_one] using Nat.mul_le_mul_left k (show 1 ≤ k by omega)
  have hkm : k*k ≤ m := paramSq k (by omega)
  have hmn : m ≤ m*h := by
    simpa only [mul_one] using Nat.mul_le_mul_left m (show 1 ≤ h by omega)
  have dd : 0 < d ∧ d ∣ m ∧ k*k*d ≤ m*h ∧ m*h < k*k*(2*d) :=
    dyadicRatio rfl (by positivity) (hkm.trans hmn) (Nat.mul_le_mul_left m (by omega))
  have ee : 0 < e ∧ e ∣ m ∧ k*e ≤ m ∧ m < k*(2*e) :=
    dyadicRatio rfl hk (hk2.trans hkm)
      (by simpa only [mul_one] using Nat.mul_le_mul_left m (show 1 ≤ k by omega))
  obtain ⟨hd,hdm,hdlo,hdhi⟩ := dd
  obtain ⟨he,hem,helo,hehi⟩ := ee
  have dsmall : 16*k*d ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      k*(16*k*d) = 16*(k*k*d) := by ring
      _ ≤ 16*(m*h) := Nat.mul_le_mul_left _ hdlo
      _ = m*(16*h) := by ring
      _ ≤ m*k := Nat.mul_le_mul_left _ hk16
      _ = k*m := by ring
  have de : 8*d ≤ e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by positivity)
    calc
      2*k*(8*d) = 16*k*d := by ring
      _ ≤ m := dsmall
      _ ≤ k*(2*e) := hehi.le
      _ = 2*k*e := by ring
  have he2 : 2 ∣ e := by
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hem
    have hj0 : j ≠ 0 := by
      intro hj0
      rw [hj0, pow_zero] at hj
      omega
    rw [hj]
    exact dvd_pow_self 2 hj0
  obtain ⟨u,hu⟩ := he2
  let s := u*h
  have h2 : 2*s = e*h := by rw [hu]; unfold s; ring
  have hs : 8 ≤ s := by
    have hh' := Nat.mul_le_mul_right h (show 1 ≤ e by omega)
    rw [one_mul] at hh'
    omega
  have ns : m*h ≤ 4*k*s := calc
    m*h ≤ k*(2*e)*h := Nat.mul_le_mul_right h hehi.le
    _ = 2*k*(e*h) := by ring
    _ = 4*k*s := by rw [← h2]; ring
  have nn : 2*k*s ≤ m*h := calc
    2*k*s = k*(2*s) := by ring
    _ = k*e*h := by rw [h2]; ring
    _ ≤ m*h := Nat.mul_le_mul_right h helo
  have s32 : 32*s ≤ m := calc
    32*s = 16*(2*s) := by ring
    _ = (16*h)*e := by rw [h2]; ring
    _ ≤ m := (Nat.mul_le_mul_right e hk16).trans helo
  have hkd : k*d ≤ 4*s := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      k*(k*d) = k*k*d := by ring
      _ ≤ 4*k*s := hdlo.trans ns
      _ = k*(4*s) := by ring
  have h4m : 4*m ≤ k*s := by
    nlinarith only [ns, Nat.mul_le_mul_left m hh]
  let b := 6*s^2/m
  have db : 4*d ≤ b := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      k*(4*d*m) = (k*d)*(4*m) := by ring
      _ ≤ (4*s)*(k*s) := Nat.mul_le_mul hkd h4m
      _ = 4*(k*s^2) := by ring
      _ ≤ 6*(k*s^2) := Nat.mul_le_mul_right _ (by decide)
      _ = k*(6*s^2) := by ring
  have bs : b < s := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    calc
      6*s^2 = s*(6*s) := by ring
      _ < s*m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have b1 : m*b ≤ 6*s^2+2*m := (Nat.mul_div_le _ _).trans (Nat.le_add_right _ _)
  have b2 : 6*s^2 ≤ m*b+2*m := by
    have hdiv := Nat.div_add_mod (6*s^2) m
    have hmod := Nat.mod_lt (6*s^2) hm
    unfold b
    omega
  have dv : 8 ∣ m := pow_dvd_pow (2 : ℕ) (show 3 ≤ k by omega)
  obtain ⟨t,ht⟩ := dv
  let p : Params := {
    m := m, h := h, d := d, e := e, v := 2*t, s := s, b := b, L := 2*(h/3)
    veven := ⟨t, by omega⟩
    mv := by omega
    dpos := hd
    dm := hdm
    em := hem
    de := de
    db := db
    bs := bs
    sv := by omega
    smin := by omega
    hmin := hh
    Leven := ⟨h/3, by omega⟩
    hL := by omega
    Lh := by omega
  }
  have ns' : 3*k*s ≤ 2*(m*h) := by nlinarith only [nn, Nat.zero_le (k*s)]
  have kk : 4*k ≤ k^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right k (by omega)
  have nd : m*h ≤ k^2*(2*d) := by rw [sq]; exact hdhi.le
  have nks : m*h ≤ k^2*s := ns.trans (Nat.mul_le_mul_right s kk)
  exact ⟨p, rfl, rfl, rfl, rfl, ns, ns', nd, nks, b1, b2⟩

end GDnine

namespace GDnine

def corr (X Y : Finset ℕ) (z : ℤ) :=
  ((X ×ˢ Y).filter fun p => (p.2 : ℤ) - (p.1 : ℤ) = z).card

namespace Params
variable (p : Params)

def f (r : ℕ) := if r+1 = p.s then 2*r+3 else 2*r+1
def pt (j t r : ℕ) := t*p.m + j*p.v + p.f r
def block (j t : ℕ) := (Finset.range p.s).image (p.pt j t)
def B := p.block 0 1 ∪ p.block 1 1 ∪ p.block 2 (1+p.L)
def C := p.block 0 1 ∪ p.block 1 (1+p.L) ∪ p.block 2 (1+p.L)
def elev (r : ℕ) := if r < 2*p.d then 0 else if r < 4*p.d then 2 else 4
def ap (r : ℕ) := p.pt 0 (p.elev r) r
def A := (Finset.range p.b).image p.ap ∪ p.block 1 (1+p.L) ∪
  (Finset.range (p.s-p.b)).image (p.pt 3 0)
def inj (X : Finset ℕ) := ∀ x ∈ X, ∀ y ∈ X, x % p.m = y % p.m → x = y
def hit (X Y : Finset ℕ) (j : ℤ) := corr X Y (j*p.m)
def H (X Y : Finset ℕ) := ((X ×ˢ Y).filter fun a =>
    a.1 % p.m = a.2 % p.m ∧ a.1 % (2*p.m) ≠ a.2 % (2*p.m)).card
def plus (X Y : Finset ℕ) := X.filter fun x => x+p.m ∈ Y
def minus (X Y : Finset ℕ) := X.filter fun x => p.m ≤ x ∧ x-p.m ∈ Y
def F (X Y : Finset ℕ) (q : ℕ) := ∑ i ∈ Finset.range q,
    min (((p.plus X Y).filter fun x => x % q = i).card) (((p.minus X Y).filter fun x => x % q = i).card)

end Params
end GDnine

namespace GDnine.Params

variable (p : Params)
theorem vpos : 0 < p.v := by have := p.sv; omega
theorem mpos : 0 < p.m := by rw [p.mv]; have := p.vpos; omega

theorem f_lt {r : ℕ} (hr : r < p.s) : p.f r < p.v := by
  have := p.sv
  unfold f
  split <;> omega

theorem f_inj {r s : ℕ} (hr : r < p.s) (hs : s < p.s) (he : p.f r = p.f s) :
    r = s := by
  unfold f at he
  split_ifs at he <;> omega

theorem loc_lt {j r : ℕ} (hj : j < 4) (hr : r < p.s) : j*p.v + p.f r < p.m := by
  have h := Nat.mul_le_mul_right p.v (show j ≤ 3 by omega)
  have := p.f_lt hr
  rw [p.mv]
  omega

theorem pt_mod {j t r : ℕ} (hj : j < 4) (hr : r < p.s) :
    p.pt j t r % p.m = j*p.v + p.f r := by
  rw [pt, add_assoc,mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt (p.loc_lt hj hr)]

theorem pt_unique {i j u t r s : ℕ} (hi : i < 4) (hj : j < 4) (hr : r < p.s) (hs : s < p.s)
    (he : p.pt i u r % p.m = p.pt j t s % p.m) : i=j ∧ r=s := by
  rw [p.pt_mod hi hr,p.pt_mod hj hs] at he
  have h := congrArg (· % p.v) he
  simp only [mul_comm i p.v,mul_comm j p.v,Nat.mul_add_mod,Nat.mod_eq_of_lt (p.f_lt hr),Nat.mod_eq_of_lt (p.f_lt hs)] at h
  rw [h] at he
  exact ⟨Nat.eq_of_mul_eq_mul_right p.vpos (Nat.add_right_cancel he),p.f_inj hr hs h⟩

end GDnine.Params

namespace GDnine.Params
variable (p : Params)

structure Good (X L : Finset ℕ) (c : ℕ) : Prop where
  size : X.card = c
  reduced : p.inj X
  mem : ∀ x ∈ X, ∃ j ∈ L, j < 4 ∧ ∃ r < p.s, ∃ t < p.h, x = p.pt j t r

theorem good_image {N j : ℕ} (hN : N ≤ p.s) (hj : j < 4)
    (height : ℕ → ℕ) (ht : ∀ r, height r < p.h) :
    p.Good ((Finset.range N).image fun r => p.pt j (height r) r) {j} N := by
  have h {r s : ℕ} (hr : r ∈ Finset.range N) (hs : s ∈ Finset.range N)
      (e : p.pt j (height r) r % p.m = p.pt j (height s) s % p.m) : r = s :=
    (p.pt_unique hj hj (lt_of_lt_of_le (Finset.mem_range.mp hr) hN)
      (lt_of_lt_of_le (Finset.mem_range.mp hs) hN) e).2
  constructor
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r hr s hs e
    exact h hr hs (congrArg (· % p.m) e)
  · intro x hx y hy he
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
    rw [h hr hs he]
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j,Finset.mem_singleton_self _,hj,r,lt_of_lt_of_le (Finset.mem_range.mp hr) hN,
      height r,ht r,rfl⟩

theorem Good.join {p : Params} {X Y L M : Finset ℕ} {a b : ℕ} (u : p.Good X L a)
    (v : p.Good Y M b) (hd : Disjoint L M) : p.Good (X ∪ Y) (L ∪ M) (a+b) := by
  have diff : ∀ x ∈ X, ∀ y ∈ Y, x % p.m ≠ y % p.m := by
    intro x hx y hy e
    obtain ⟨i,hi,hi',r,hr,t,_,rfl⟩ := u.mem x hx
    obtain ⟨j,hj,hj',s,hs,w,_,rfl⟩ := v.mem y hy
    exact Finset.disjoint_left.mp hd hi ((p.pt_unique hi' hj' hr hs e).1.symm ▸ hj)
  constructor
  · rw [Finset.card_union_of_disjoint, u.size, v.size]
    exact Finset.disjoint_left.mpr fun x hx hy => diff x hx x hy rfl
  · intro x hx y hy he
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact u.reduced x hx y hy he
    · exact (diff x hx y hy he).elim
    · exact (diff y hy x hx he.symm).elim
    · exact v.reduced x hx y hy he
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨j,hj,hu⟩ := u.mem x hx
      exact ⟨j,Finset.mem_union_left M hj,hu⟩
    · obtain ⟨j,hj,hv⟩ := v.mem x hx
      exact ⟨j,Finset.mem_union_right L hj,hv⟩

theorem Good.bounds {p : Params} {X L : Finset ℕ} {c : ℕ} (u : p.Good X L c)
    (x : ℕ) (hx : x ∈ X) : x < p.m * p.h ∧ Odd x := by
  obtain ⟨j,_,hj,r,hr,t,ht,rfl⟩ := u.mem x hx
  constructor
  · have h := Nat.mul_le_mul_right p.m (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul,mul_comm p.h] at h
    have := p.loc_lt hj hr
    unfold pt
    omega
  · have hev : Even p.m := by rw [p.mv]; exact p.veven.mul_left 4
    have hf : Odd (p.f r) := by
      unfold f
      split
      · exact ⟨r+1, by ring⟩
      · exact ⟨r,rfl⟩
    exact ((hev.mul_left t).add (p.veven.mul_left j)).add_odd hf

theorem good_block {j t : ℕ} (hj : j < 4) (ht : t < p.h) :
    p.Good (p.block j t) {j} p.s := p.good_image le_rfl hj (fun _ => t) (fun _ => ht)

theorem good_A : p.Good p.A ({0} ∪ {1} ∪ {3}) (2*p.s) := by
  have h := p.hmin
  have he : ∀ r, p.elev r < p.h := by
    intro r
    unfold elev
    split_ifs <;> omega
  have u := p.good_image p.bs.le (show 0 < 4 by decide) p.elev he
  have v := p.good_block (show 1 < 4 by decide) (show 1+p.L < p.h by have := p.Lh; omega)
  have w := p.good_image (Nat.sub_le p.s p.b) (show 3 < 4 by decide) (fun _ => 0) (fun _ => by omega)
  rw [show 2*p.s = p.b+p.s+(p.s-p.b) by have := p.bs; omega]
  exact (u.join v (by decide)).join w (by decide)

theorem good_B : p.Good p.B ({0} ∪ {1} ∪ {2}) (3*p.s) := by
  have h := p.hmin
  have := p.Lh
  rw [show 3*p.s = p.s+p.s+p.s by omega]
  exact ((p.good_block (by decide) (by omega)).join (p.good_block (by decide)
    (by omega)) (by decide)).join (p.good_block (by decide) (by omega)) (by decide)

theorem good_C : p.Good p.C ({0} ∪ {1} ∪ {2}) (3*p.s) := by
  have h := p.hmin
  have := p.Lh
  rw [show 3*p.s = p.s+p.s+p.s by omega]
  exact ((p.good_block (by decide) (by omega)).join (p.good_block (by decide)
    (by omega)) (by decide)).join (p.good_block (by decide) (by omega)) (by decide)

theorem common (k : ℕ) (h1 : p.m*p.h ≤ 4*k*p.s) (h2 : 3*k*p.s ≤ 2*(p.m*p.h)) :
    ∀ X ∈ ([p.A,p.B,p.C] : List (Finset ℕ)),
    X ⊆ Finset.range (p.m*p.h) ∧ (∀ x ∈ X, Odd x) ∧ p.inj X ∧
    p.m*p.h ≤ 2*k*X.card ∧ k*X.card ≤ 2*(p.m*p.h) := by
  intro X hX
  have aux {Y L c} (hy : p.Good Y L c) (lo : 2*p.s ≤ c) (hi : c ≤ 3*p.s) :
      Y ⊆ Finset.range (p.m*p.h) ∧ (∀ x ∈ Y, Odd x) ∧ p.inj Y ∧
      p.m*p.h ≤ 2*k*Y.card ∧ k*Y.card ≤ 2*(p.m*p.h) := by
    refine ⟨fun x hx => Finset.mem_range.mpr (hy.bounds x hx).1,
      fun x hx => (hy.bounds x hx).2, hy.reduced, ?_, ?_⟩
    · rw [hy.size]
      exact h1.trans ((show 4*k*p.s = 2*k*(2*p.s) by ring).le.trans (Nat.mul_le_mul_left _ lo))
    · rw [hy.size]
      exact (Nat.mul_le_mul_left k hi).trans ((show k*(3*p.s)=3*k*p.s by ring).le.trans h2)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl|rfl|rfl
  · exact aux p.good_A le_rfl (by omega)
  · exact aux p.good_B (by omega) le_rfl
  · exact aux p.good_C (by omega) le_rfl

end GDnine.Params

namespace GDnine.Params

private abbrev HIndex := Fin 3 × ℕ

private def hGrid (p : Params) : Finset HIndex := Finset.univ ×ˢ Finset.range p.s

private def hLayer (p : Params) (r : Fin 3 → ℕ) (u : HIndex) : ℕ :=
  p.pt u.1.val (r u.1) u.2

private def hLow (p : Params) (j : Fin 3) : ℕ := if j = 2 then 1+p.L else 1
private def hHigh (p : Params) (j : Fin 3) : ℕ := if j = 0 then 1 else 1+p.L

private theorem hGridMem (p : Params) (u : HIndex) : u ∈ p.hGrid ↔ u.2 < p.s := by
  simp [hGrid]

private theorem hCorr {D : Finset HIndex} {f : HIndex → ℕ}
    (hi : Set.InjOn f ↑D) (z : ℤ) :
    corr (D.image f) (D.image f) z =
      ((D ×ˢ D).filter fun u => (f u.2:ℤ) - (f u.1:ℤ) = z).card := by
  symm
  refine Finset.card_bij (fun u _ => (f u.1,f u.2)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩,he⟩
  · intro u hu v hv he
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
    obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
    exact Prod.ext (hi h₁ h₃ (congrArg Prod.fst he)) (hi h₂ h₄ (congrArg Prod.snd he))
  · rintro ⟨a,b⟩ h
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    change a ∈ D.image f at ha
    change b ∈ D.image f at hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,he⟩,rfl⟩

private def hFlip (u : HIndex × HIndex) : HIndex × HIndex :=
  ((u.2.1.rev,u.1.2),(u.1.1.rev,u.2.2))

private theorem hInvol (u : HIndex × HIndex) : hFlip (hFlip u) = u := by
  simp only [hFlip, Fin.rev_rev]

private theorem hFlipMem (p : Params) (u : HIndex × HIndex) :
    hFlip u ∈ p.hGrid ×ˢ p.hGrid ↔ u ∈ p.hGrid ×ˢ p.hGrid := by
  simp only [Finset.mem_product,p.hGridMem,hFlip]

variable (p : Params)

private theorem hImage (r : Fin 3 → ℕ) :
    p.hGrid.image (p.hLayer r) =
      p.block 0 (r 0) ∪ p.block 1 (r 1) ∪ p.block 2 (r 2) := by
  ext x
  simp only [Finset.mem_union, block, Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,h,hx⟩
    have hj := Finset.mem_range.mpr ((p.hGridMem _).mp h)
    fin_cases i
    · exact .inl (.inl ⟨j,hj,hx⟩)
    · exact .inl (.inr ⟨j,hj,hx⟩)
    · exact .inr ⟨j,hj,hx⟩
  · rintro ((⟨j,hj,hx⟩ | ⟨j,hj,hx⟩) | ⟨j,hj,hx⟩)
    · exact ⟨(0,j),(p.hGridMem _).mpr (Finset.mem_range.mp hj),hx⟩
    · exact ⟨(1,j),(p.hGridMem _).mpr (Finset.mem_range.mp hj),hx⟩
    · exact ⟨(2,j),(p.hGridMem _).mpr (Finset.mem_range.mp hj),hx⟩

private theorem hB : p.B = p.hGrid.image (p.hLayer p.hLow) := by
  rw [p.hImage]
  simp [B,hLow]

private theorem hC : p.C = p.hGrid.image (p.hLayer p.hHigh) := by
  rw [p.hImage]
  simp [C,hHigh]

private theorem hMod (u : HIndex) :
    p.hLayer p.hLow u % (2*p.m) = p.hLayer p.hHigh u % (2*p.m) := by
  obtain ⟨j,x⟩ := u
  fin_cases j
  · rfl
  · obtain ⟨t,ht⟩ := p.Leven
    have he : p.hLayer p.hHigh (1,x) = p.hLayer p.hLow (1,x) + t*(2*p.m) := by
      norm_num [hLayer, hLow, hHigh, pt, ht]
      ring
    change p.hLayer p.hLow (1,x) % (2*p.m) = p.hLayer p.hHigh (1,x) % (2*p.m)
    rw [he, Nat.add_mul_mod_self_right]
  · rfl

private theorem hMirror (j : Fin 3) :
    p.hHigh j.rev * p.m + j.rev.val * p.v + (p.hLow j * p.m + j.val * p.v) =
      (2+p.L)*p.m + 2*p.v := by
  fin_cases j <;> norm_num [hLow, hHigh, Fin.rev] <;> ring

private theorem hDifference (u : HIndex × HIndex) :
    (p.hLayer p.hHigh (hFlip u).2 : ℤ) - p.hLayer p.hHigh (hFlip u).1 =
      (p.hLayer p.hLow u.2 : ℤ) - p.hLayer p.hLow u.1 := by
  have h₁ := p.hMirror u.1.1
  have h₂ := p.hMirror u.2.1
  simp only [hLayer, hFlip, pt]
  omega

private theorem hInjective (r : Fin 3 → ℕ) : Set.InjOn (p.hLayer r) ↑p.hGrid := by
  intro u hu v hv h
  have h₁ := (p.hGridMem u).mp hu
  have h₂ := (p.hGridMem v).mp hv
  unfold hLayer at h
  have he := p.pt_unique (by omega : u.1.val < 4) (by omega : v.1.val < 4) h₁ h₂
    (congrArg (· % p.m) h)
  exact Prod.ext (Fin.ext he.1) he.2

theorem sameResidue (r : ℕ) :
    (p.B.filter fun x => x % (2*p.m) = r).card =
      (p.C.filter fun x => x % (2*p.m) = r).card := by
  rw [p.hB, p.hC, Finset.filter_image, Finset.filter_image]
  rw [Finset.card_image_of_injOn ((p.hInjective p.hLow).mono (Finset.filter_subset _ _)),
    Finset.card_image_of_injOn ((p.hInjective p.hHigh).mono (Finset.filter_subset _ _))]
  simp only [p.hMod]

theorem sameCorr (z : ℤ) : corr p.B p.B z = corr p.C p.C z := by
  rw [p.hB, p.hC, hCorr (p.hInjective _), hCorr (p.hInjective _)]
  refine Finset.card_bij' (fun u _ => hFlip u) (fun u _ => hFlip u) ?_ ?_
    (fun u _ => hInvol u) (fun u _ => hInvol u)
  · intro u hu
    rw [Finset.mem_filter, p.hFlipMem, p.hDifference]
    exact Finset.mem_filter.mp hu
  · intro u hu
    rw [Finset.mem_filter, p.hFlipMem, ← p.hDifference, hInvol]
    exact Finset.mem_filter.mp hu

private def hTop : ℕ := p.m + p.L*p.m + 2*p.v + (2*p.s+1)

private theorem hBounds {c : ℕ} (hc : c ∈ p.C) :
    p.m+1 ≤ c ∧ c ≤ p.hTop ∧ c ≠ p.m+p.v+1 ∧ c+2 ≠ p.hTop := by
  have hs := p.smin
  have hv := p.sv
  have hm : 0 < p.L*p.m := Nat.mul_pos (by have := p.hL; omega) p.mpos
  rw [C, Finset.mem_union, Finset.mem_union] at hc
  rcases hc with (hc | hc) | hc
  all_goals
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
    have h := Finset.mem_range.mp hr
    simp only [pt, f, hTop, add_mul, zero_mul, one_mul]
    split <;> omega

private theorem hWitness :
    p.m+1 ∈ p.B ∧ p.m+3 ∈ p.B ∧ p.m+p.v+1 ∈ p.B ∧ p.hTop ∈ p.B := by
  have hs := p.smin
  have hz : 0 ∈ Finset.range p.s := Finset.mem_range.mpr (by omega)
  have ho : 1 ∈ Finset.range p.s := Finset.mem_range.mpr (by omega)
  have ht : p.s-1 ∈ Finset.range p.s := Finset.mem_range.mpr (by omega)
  have h₁ : p.pt 0 1 0 = p.m+1 := by simp [pt,f,show 1 ≠ p.s by omega]
  have h₂ : p.pt 0 1 1 = p.m+3 := by norm_num [pt,f,show 2 ≠ p.s by omega]
  have h₃ : p.pt 1 1 0 = p.m+p.v+1 := by simp [pt,f,show 1 ≠ p.s by omega]
  have h₄ : p.pt 2 (1+p.L) (p.s-1) = p.hTop := by
    rw [pt, f, ite_eq_left (by omega : p.s - 1 + 1 = p.s), hTop, add_mul, one_mul]
    omega
  refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0,hz,h₁⟩)),
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1,ho,h₂⟩)),
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0,hz,h₃⟩)),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.s-1,ht,h₄⟩)⟩

theorem noMotion (z s : ℤ) (hs : s = 1 ∨ s = -1) :
    ¬ (∀ x : ℤ, (∃ b ∈ p.B, x = s*(b:ℤ) + z) ↔ ∃ c ∈ p.C, x = (c:ℤ)) := by
  intro h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.hWitness
  have hmap (b : ℕ) (hb : b ∈ p.B) : ∃ c ∈ p.C, s*(b:ℤ) + z = (c:ℤ) :=
    (h _).mp ⟨b,hb,rfl⟩
  obtain ⟨u,hu,eu⟩ := hmap _ h₁
  obtain ⟨v,hv,ev⟩ := hmap _ h₄
  have hbu := p.hBounds hu
  have hbv := p.hBounds hv
  rcases hs with rfl | rfl
  · obtain ⟨w,hw,ew⟩ := hmap _ h₃
    have hbw := p.hBounds hw
    simp only [one_mul] at eu ev ew
    omega
  · obtain ⟨w,hw,ew⟩ := hmap _ h₂
    have hbw := p.hBounds hw
    simp only [neg_one_mul] at eu ev ew
    omega

end GDnine.Params

namespace GDnine.Params

variable (p : Params)

def target (t : ℕ) := p.block 0 1 ∪ p.block 1 (1+t) ∪ p.block 2 (1+p.L)
def leftPair (r : ℕ) : ℕ × ℕ := (p.ap r,p.pt 0 1 r)
def midPair (t r : ℕ) : ℕ × ℕ := (p.pt 1 (1+p.L) r,p.pt 1 (1+t) r)

theorem matchPairs (t x y : ℕ) :
    x ∈ p.A ∧ y ∈ p.target t ∧ x % p.m = y % p.m ↔
      (∃ r < p.b, p.leftPair r = (x,y)) ∨ (∃ r < p.s, p.midPair t r = (x,y)) := by
  constructor
  · rintro ⟨hx,hy,he⟩
    simp only [A,target,block,Finset.mem_union,Finset.mem_image,Finset.mem_range,ap] at hx hy
    rcases hx with ((⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)|⟨r,hr,rfl⟩)
    · have h := hr.trans p.bs
      rcases hy with ((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩)
      · obtain rfl := (p.pt_unique (by decide) (by decide) h hs he).2
        exact .inl ⟨r,hr,rfl⟩
      · have h' := (p.pt_unique (by decide) (by decide) h hs he).1
        omega
      · have h' := (p.pt_unique (by decide) (by decide) h hs he).1
        omega
    · rcases hy with ((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩)
      · have h' := (p.pt_unique (by decide) (by decide) hr hs he).1
        omega
      · obtain rfl := (p.pt_unique (by decide) (by decide) hr hs he).2
        exact .inr ⟨r,hr,rfl⟩
      · have h' := (p.pt_unique (by decide) (by decide) hr hs he).1
        omega
    · have h : r < p.s := by omega
      rcases hy with ((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩) <;>
        have h' := (p.pt_unique (by decide) (by decide) h hs he).1 <;> omega
  · simp only [leftPair,midPair,Prod.mk.injEq]
    rintro (⟨r,hr,rfl,rfl⟩|⟨r,hr,rfl,rfl⟩)
    · refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,rfl⟩)),
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr (hr.trans p.bs),rfl⟩)),?_⟩
      rw [ap,p.pt_mod (by decide) (hr.trans p.bs),p.pt_mod (by decide) (hr.trans p.bs)]
    · refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,rfl⟩)),
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,rfl⟩)),?_⟩
      rw [p.pt_mod (by decide) hr,p.pt_mod (by decide) hr]

theorem leftDiff (r : ℕ) :
    ((p.leftPair r).2 : ℤ) - (p.leftPair r).1 = (1-(p.elev r:ℤ))*p.m := by
  simp only [leftPair,ap,pt]
  push_cast
  ring

theorem midDiff (t r : ℕ) :
    ((p.midPair t r).2 : ℤ) - (p.midPair t r).1 = ((t:ℤ)-p.L)*p.m := by
  simp only [midPair,pt]
  push_cast
  ring

theorem leftInj : Set.InjOn p.leftPair (↑(Finset.range p.b)) := by
  intro r hr s hs he
  have h := congrArg (fun z : ℕ × ℕ => z.2 % p.m) he
  exact (p.pt_unique (i:=0) (j:=0) (u:=1) (t:=1) (by decide) (by decide)
    ((Finset.mem_range.mp hr).trans p.bs) ((Finset.mem_range.mp hs).trans p.bs) h).2

theorem midInj (t : ℕ) : Set.InjOn (p.midPair t) (↑(Finset.range p.s)) := by
  intro r hr s hs he
  have h := congrArg (fun z : ℕ × ℕ => z.2 % p.m) he
  exact (p.pt_unique (i:=1) (j:=1) (u:=1+t) (t:=1+t) (by decide) (by decide)
    (Finset.mem_range.mp hr) (Finset.mem_range.mp hs) h).2

end GDnine.Params

namespace GDnine.Params
variable (p : Params)

theorem diff_mod {x y : ℕ} {j : ℤ} (h : (y:ℤ) - x = j * p.m) :
    x % p.m = y % p.m :=
  Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨j,h.trans (mul_comm _ _)⟩)

theorem diff_even {x y : ℕ} {j : ℤ} (h : (y:ℤ) - x = j * p.m) :
    x % (2*p.m) = y % (2*p.m) ↔ Even j := by
  change x ≡ y [MOD 2*p.m] ↔ _
  rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd,h,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,mul_right_cancel₀ (show (p.m:ℤ) ≠ 0 from by exact_mod_cast p.mpos.ne') ?_⟩
    rw [ha]
    ring
  · rintro ⟨a,rfl⟩
    exact ⟨a,by ring⟩

def atDiff (t : ℕ) (j : ℤ) := (p.A ×ˢ p.target t).filter fun z =>
  (z.2 : ℤ) - z.1 = j*p.m

def rows (j : ℤ) := (Finset.range p.b).filter fun r => 1-(p.elev r:ℤ) = j

theorem atDiff_eq (t : ℕ) (j : ℤ) :
    p.atDiff t j = (p.rows j).image p.leftPair ∪
      (if (t:ℤ)-p.L = j then (Finset.range p.s).image (p.midPair t) else ∅) := by
  have hn : (p.m:ℤ) ≠ 0 := by exact_mod_cast p.mpos.ne'
  ext ⟨x,y⟩
  rw [atDiff, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
  constructor
  · rintro ⟨⟨hx,hy⟩,he⟩
    have hm := (p.matchPairs t x y).mp ⟨hx,hy,p.diff_mod he⟩
    rcases hm with ⟨r,hr,hp⟩|⟨r,hr,hp⟩
    · rw [← hp,p.leftDiff] at he
      exact .inl (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hr,mul_right_cancel₀ hn he⟩,hp⟩)
    · rw [← hp,p.midDiff] at he
      rw [ite_eq_left (mul_right_cancel₀ hn he)]
      exact .inr (Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,hp⟩)
  · rintro (h|h)
    · obtain ⟨r,hr,hp⟩ := Finset.mem_image.mp h
      obtain ⟨hr,hj⟩ := Finset.mem_filter.mp hr
      obtain ⟨hx,hy,_⟩ := (p.matchPairs t x y).mpr (.inl ⟨r,Finset.mem_range.mp hr,hp⟩)
      exact ⟨⟨hx,hy⟩,by rw [← hp,p.leftDiff,hj]⟩
    · split at h
      next hj =>
        obtain ⟨r,hr,hp⟩ := Finset.mem_image.mp h
        obtain ⟨hx,hy,_⟩ := (p.matchPairs t x y).mpr (.inr ⟨r,Finset.mem_range.mp hr,hp⟩)
        exact ⟨⟨hx,hy⟩,by rw [← hp,p.midDiff,hj]⟩
      next => exact (Finset.notMem_empty _ h).elim

theorem atDiff_left {t : ℕ} {j : ℤ} (h : (t:ℤ)-p.L ≠ j) :
    p.atDiff t j = (p.rows j).image p.leftPair := by
  rw [p.atDiff_eq, ite_eq_right h, Finset.union_empty]

theorem hit_rows {t : ℕ} {j : ℤ} (h : (t:ℤ)-p.L ≠ j) :
    p.hit p.A (p.target t) j = (p.rows j).card := by
  change (p.atDiff t j).card = _
  rw [p.atDiff_left h]
  exact Finset.card_image_of_injOn (p.leftInj.mono fun _ hr => (Finset.mem_filter.mp hr).1)

theorem H_eq : p.H p.A p.B = p.b := by
  let s := (p.A ×ˢ p.B).filter fun a =>
    a.1 % p.m = a.2 % p.m ∧ a.1 % (2*p.m) ≠ a.2 % (2*p.m)
  have he : s = (Finset.range p.b).image p.leftPair := by
    ext ⟨x,y⟩
    simp only [s, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx,hy⟩,hm,hne⟩
      rcases (p.matchPairs 0 x y).mp ⟨hx,hy,hm⟩ with ⟨r,hr,hp⟩|⟨r,_,hp⟩
      · exact Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,hp⟩
      · have hd := p.midDiff 0 r
        rw [hp] at hd
        exfalso
        apply hne
        apply (p.diff_even hd).mpr
        simpa only [Nat.cast_zero,zero_sub,even_neg] using
          (show Even (p.L:ℤ) from by exact_mod_cast p.Leven)
    · intro h
      obtain ⟨r,hr,hp⟩ := Finset.mem_image.mp h
      obtain ⟨hx,hy,hm⟩ := (p.matchPairs 0 x y).mpr (.inl ⟨r,Finset.mem_range.mp hr,hp⟩)
      refine ⟨⟨hx,hy⟩,hm,?_⟩
      have hd := p.leftDiff r
      rw [hp] at hd
      intro he
      obtain ⟨a,ha⟩ := (p.diff_even hd).mp he
      unfold elev at ha
      split_ifs at ha <;> omega
  change s.card = _
  rw [he,Finset.card_image_of_injOn p.leftInj,Finset.card_range]

end GDnine.Params

namespace GDnine.Params

variable (p : Params)

theorem rows_pos : p.rows 1 = Finset.range (2*p.d) := by
  have := p.db
  ext r
  rw [rows,Finset.mem_filter]
  simp only [Finset.mem_range,elev]
  split_ifs <;> omega

theorem rows_neg : p.rows (-1) =
    (Finset.range (2*p.d)).image (fun r => r+2*p.d) := by
  have := p.db
  ext r
  rw [rows,Finset.mem_filter]
  simp only [Finset.mem_range,Finset.mem_image,elev]
  constructor
  · rintro ⟨hr,he⟩
    refine ⟨r-2*p.d,?_⟩
    split_ifs at he <;> omega
  · rintro ⟨s,hs,rfl⟩
    split_ifs <;> omega

theorem rows_zero : p.rows 0 = ∅ := by
  ext r
  rw [rows,Finset.mem_filter]
  simp only [Finset.mem_range,Finset.notMem_empty,iff_false,elev]
  split_ifs <;> omega

theorem hit_pos : p.hit p.A p.B 1 = 2*p.d := by
  have h : (↑(0 : ℕ) : ℤ) - ↑p.L ≠ 1 := by omega
  exact (p.hit_rows h).trans (by rw [p.rows_pos,Finset.card_range])

theorem hit_neg : p.hit p.A p.B (-1) = 2*p.d := by
  have := p.hL
  have := p.hmin
  have h : (↑(0 : ℕ) : ℤ) - ↑p.L ≠ -1 := by omega
  rw [show p.B = p.target 0 from rfl, p.hit_rows h, p.rows_neg,
    Finset.card_image_of_injective _ (add_left_injective _),Finset.card_range]

theorem hit_B_zero : p.hit p.A p.B 0 = 0 := by
  have := p.hL
  have := p.hmin
  have h : (↑(0 : ℕ) : ℤ) - ↑p.L ≠ 0 := by omega
  exact (p.hit_rows h).trans (by rw [p.rows_zero,Finset.card_empty])

theorem hit_C_zero : p.hit p.A p.C 0 = p.s := by
  change (p.atDiff p.L 0).card = _
  rw [p.atDiff_eq, p.rows_zero, Finset.image_empty, Finset.empty_union,
    ite_eq_left (sub_self _), Finset.card_image_of_injOn (p.midInj _),Finset.card_range]

theorem hit_eq (j : ℤ) (hj : Odd j ∨ (j ≠ 0 ∧ 2*j.natAbs ≤ p.h)) :
    p.hit p.A p.B j = p.hit p.A p.C j := by
  have := p.hL
  have ht : (↑(0 : ℕ) : ℤ) - ↑p.L ≠ j := by
    rcases hj with ⟨x,hx⟩|⟨_,h'⟩
    · obtain ⟨a,ha⟩ := p.Leven
      omega
    · omega
  have hu : (p.L:ℤ) - ↑p.L ≠ j := by
    rcases hj with ⟨x,hx⟩|⟨h',_⟩ <;> omega
  exact (p.hit_rows ht).trans (p.hit_rows hu).symm

theorem plus_of (t : ℕ) (ht : (t:ℤ)-p.L ≠ 1) :
    p.plus p.A (p.target t) = (Finset.range (2*p.d)).image p.ap := by
  have he : p.plus p.A (p.target t) = (p.atDiff t 1).image Prod.fst := by
    ext x
    simp only [plus,atDiff,Finset.mem_filter,Finset.mem_image,Finset.mem_product,one_mul]
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨(x,x+p.m),⟨⟨hx,hy⟩,by simp⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hd⟩,rfl⟩
      have h : u+p.m = v := by omega
      exact ⟨hu,h.symm ▸ hv⟩
  rw [he,p.atDiff_left ht,p.rows_pos,Finset.image_image]
  rfl

theorem minus_of (t : ℕ) (ht : (t:ℤ)-p.L ≠ -1) :
    p.minus p.A (p.target t) = (Finset.range (2*p.d)).image (fun r => p.ap (r+2*p.d)) := by
  have he : p.minus p.A (p.target t) = (p.atDiff t (-1)).image Prod.fst := by
    ext x
    simp only [minus,atDiff,Finset.mem_filter,Finset.mem_image,Finset.mem_product,neg_one_mul]
    constructor
    · rintro ⟨hx,hm,hy⟩
      exact ⟨(x,x-p.m),⟨⟨hx,hy⟩,by simp only; omega⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hd⟩,rfl⟩
      have h : u-p.m = v := by omega
      exact ⟨hu,by omega,h.symm ▸ hv⟩
  rw [he,p.atDiff_left ht,p.rows_neg,Finset.image_image,Finset.image_image]
  rfl

theorem plus_B : p.plus p.A p.B = (Finset.range (2*p.d)).image p.ap :=
  p.plus_of 0 (by omega)

theorem plus_C : p.plus p.A p.C = (Finset.range (2*p.d)).image p.ap :=
  p.plus_of p.L (by omega)

theorem minus_B : p.minus p.A p.B =
    (Finset.range (2*p.d)).image (fun r => p.ap (r+2*p.d)) :=
  p.minus_of 0 (by have := p.hL; have := p.hmin; omega)

theorem minus_C : p.minus p.A p.C =
    (Finset.range (2*p.d)).image (fun r => p.ap (r+2*p.d)) :=
  p.minus_of p.L (by omega)

end GDnine.Params

namespace GDnine.Params

variable (p : Params)

theorem Fmod {q r : ℕ} (hq : q ∣ p.m) (hr : r < 4*p.d) :
    p.ap r % q = (2*r+1) % q := by
  have hs := p.db.trans_lt p.bs
  rw [ap, ← Nat.mod_mod_of_dvd _ hq, p.pt_mod (by decide) (hr.trans hs),
    zero_mul, zero_add, f, ite_eq_right (by omega)]

theorem Fcount (a q i : ℕ) (ha : a ≤ 2*p.d) (hq : q ∣ p.m) :
    (((Finset.range (2*p.d)).image (fun r => p.ap (r+a))).filter
      (fun x => x % q = i)).card =
    ((Finset.range (2*p.d)).filter fun r => (2*(r+a)+1) % q = i).card := by
  rw [Finset.filter_image]
  have he : ((Finset.range (2*p.d)).filter fun r => p.ap (r+a) % q = i) =
      ((Finset.range (2*p.d)).filter fun r => (2*(r+a)+1) % q = i) := by
    apply Finset.filter_congr
    intro r hr
    have := Finset.mem_range.mp hr
    rw [p.Fmod hq (by omega)]
  rw [he]
  apply Finset.card_image_of_injOn
  intro r hr s hs heq
  have hr' := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hs' := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  have hh := p.db.trans_lt p.bs
  have hem := congrArg (fun x => x % p.m) heq
  exact Nat.add_right_cancel (p.pt_unique (i:=0) (j:=0) (u:=p.elev (r+a))
    (t:=p.elev (s+a)) (r:=r+a) (s:=s+a) (by decide) (by decide)
    (by omega) (by omega) hem).2

theorem Fd : p.F p.A p.B p.d = 2*p.d := by
  rw [F, p.plus_B, p.minus_B]
  trans ∑ i ∈ Finset.range p.d,
    ((Finset.range (2*p.d)).filter fun r => (2*r+1) % p.d = i).card
  · apply Finset.sum_congr rfl
    intro i _
    have h0 := p.Fcount 0 p.d i (by omega) p.dm
    simp only [Nat.add_zero] at h0
    rw [h0, p.Fcount (2*p.d) p.d i le_rfl p.dm]
    have he (r : ℕ) : (2*(r+2*p.d)+1) % p.d = (2*r+1) % p.d := by
      rw [show 2*(r+2*p.d)+1 = p.d*4+(2*r+1) by omega, Nat.mul_add_mod]
    simp only [he, min_self]
  · exact (Finset.card_eq_sum_card_fiberwise (s := Finset.range (2*p.d))
      (t := Finset.range p.d) (f := fun r => (2*r+1) % p.d)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ p.dpos))).symm.trans
        (Finset.card_range _)

theorem Fe : p.F p.A p.B p.e = 0 := by
  rw [F, p.plus_B, p.minus_B]
  apply Finset.sum_eq_zero
  intro i _
  have h0 := p.Fcount 0 p.e i (by omega) p.em
  simp only [Nat.add_zero] at h0
  rw [h0, p.Fcount (2*p.d) p.e i le_rfl p.em]
  have := p.de
  by_cases hi : i < 4*p.d
  · have hem : ((Finset.range (2*p.d)).filter fun r => (2*(r+2*p.d)+1) % p.e = i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
      have hr' := Finset.mem_range.mp hr
      rw [Nat.mod_eq_of_lt (by omega)] at he
      omega
    rw [hem, Finset.card_empty, Nat.min_zero]
  · have hem : ((Finset.range (2*p.d)).filter fun r => (2*r+1) % p.e = i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
      have hr' := Finset.mem_range.mp hr
      rw [Nat.mod_eq_of_lt (by omega)] at he
      omega
    rw [hem, Finset.card_empty, Nat.zero_min]

end GDnine.Params

theorem Conjectures.TriangleLogSaving.Gd09 : (open scoped Classical in
∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 16 ≤ k →
let m := (2 : ℕ)^k
let h := Nat.sqrt k
let n := m*h
let inj := fun (X : Finset ℕ) => ∀ x ∈ X, ∀ y ∈ X, x % m = y % m → x = y
let corr := fun (X Y : Finset ℕ) (z : ℤ) =>
  ((X ×ˢ Y).filter fun p => (p.2 : ℤ) - (p.1 : ℤ) = z).card
let hit := fun (X Y : Finset ℕ) (j : ℤ) => corr X Y (j*m)
let pow := fun z : ℕ => (Finset.range (k+1)).sup fun j : ℕ =>
   if (2 : ℕ)^j ≤ z then (2 : ℕ)^j else 0
let d := pow (n / (k*k))
let e := pow (m / k)
let H := fun (X Y : Finset ℕ) => ((X ×ˢ Y).filter fun p =>
    p.1 % m = p.2 % m ∧ p.1 % (2*m) ≠ p.2 % (2*m)).card
let plus := fun (X Y : Finset ℕ) => X.filter fun x => x+m ∈ Y
let minus := fun (X Y : Finset ℕ) => X.filter fun x => m ≤ x ∧ x-m ∈ Y
let F := fun (X Y : Finset ℕ) (q : ℕ) => ∑ i ∈ Finset.range q,
    min (((plus X Y).filter fun x => x % q = i).card) (((minus X Y).filter fun x => x % q = i).card)
∃ A B C : Finset ℕ,
  (∀ X ∈ ([A,B,C] : List (Finset ℕ)),
    X ⊆ Finset.range n ∧ (∀ x ∈ X, Odd x) ∧ inj X ∧ n ≤ 2*k*X.card ∧ k*X.card ≤ 2*n) ∧
  (∀ r ∈ Finset.range (2*m),
   (B.filter fun x => x % (2*m) = r).card = (C.filter fun x => x % (2*m) = r).card) ∧
  (∀ z : ℤ, corr B B z = corr C C z) ∧
  (∀ z : ℤ, ∀ s : ℤ, s = 1 ∨ s = -1 →
    ¬ (∀ x : ℤ, (∃ b ∈ B, x = s*(b:ℤ) + z) ↔ ∃ c ∈ C, x = (c:ℤ))) ∧
  (∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 2*j.natAbs ≤ h) → hit A B j = hit A C j) ∧
  n ≤ k^2 * hit A B 1 ∧ n ≤ k^2 * hit A B (-1) ∧
  plus A B = plus A C ∧ minus A B = minus A C ∧
  m * H A B ≤ A.card * B.card + 2*m ∧ A.card * B.card ≤ m * H A B + 2*m ∧
  n ≤ k^2 * F A B d ∧ F A B e = 0 ∧
  hit A B 0 = 0 ∧ n ≤ k^2 * hit A C 0) := by
  obtain ⟨k₀,h⟩ := GDnine.paramsExist
  refine ⟨k₀,?_⟩
  intro k hk hk16
  obtain ⟨p,hm,hh,hd,he,h1,h2,h3,h4,h5,h6⟩ := h k hk hk16
  dsimp only
  rw [← hm, ← hh]
  refine ⟨p.A,p.B,p.C,p.common k h1 h2,fun r _ => p.sameResidue r,
    p.sameCorr,p.noMotion,p.hit_eq,?_,?_,p.plus_B.trans p.plus_C.symm,
    p.minus_B.trans p.minus_C.symm,?_,?_,?_,?_,p.hit_B_zero,?_⟩
  · exact h3.trans_eq (congrArg (k^2 * ·) p.hit_pos.symm)
  · exact h3.trans_eq (congrArg (k^2 * ·) p.hit_neg.symm)
  · change p.m * p.H p.A p.B ≤ p.A.card*p.B.card + 2*p.m
    rw [p.H_eq, p.good_A.size, p.good_B.size, show 2*p.s*(3*p.s)=6*p.s^2 by ring]
    exact h5
  · change p.A.card*p.B.card ≤ p.m * p.H p.A p.B + 2*p.m
    rw [p.H_eq, p.good_A.size, p.good_B.size, show 2*p.s*(3*p.s)=6*p.s^2 by ring]
    exact h6
  · change p.m*p.h ≤ k^2 * p.F p.A p.B (GDnine.pow k (p.m*p.h/(k*k)))
    rw [← hd,p.Fd]
    exact h3
  · change p.F p.A p.B (GDnine.pow k (p.m/k)) = 0
    rw [← he,p.Fe]
  · exact h4.trans_eq (congrArg (k^2 * ·) p.hit_C_zero.symm)
