import Conjectures.Oeis.A256544Problem.Third
import Conjectures.Oeis.A240088.Reduction

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad

def triangle (k : ℕ) := k*(k+1)/2
def Rep (m n : ℕ) := ∃ x y z, n=triangle x/m+triangle y/m+triangle z/m

def hit (M : ℤ) (v : V) := v.x^2/M+v.y^2/M+v.z^2/M

variable {m n : ℕ} {M N L : ℤ} {v : V}

theorem three (h : 0<L) (hh : L % 8=3) : ∃ v, Free v ∧ v.mass=L := by
  have he : ¬ ∃ j k : ℕ, L.toNat = 4^j * (8*k+7) := by
    rintro ⟨j,k,hj⟩
    cases j with
    | zero => simp only [pow_zero,one_mul] at hj;omega
    | succ j => rw [pow_succ',mul_assoc] at hj;omega
  obtain ⟨a,b,c,hc⟩ :=
    (Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares.2 L.toNat).mpr he
  let z : V := ⟨a,b,c⟩
  have hz : z.mass=L := by
    change (a:ℤ)^2+b^2+c^2=L
    rw [← Int.toNat_of_nonneg h.le]
    exact_mod_cast hc
  rw [←hz]
  exact free_seed z (by omega) (by omega)

theorem seed (h : 0<L) (hh : L % 24=11) : ∃ v, Sphere L v := by
  obtain ⟨v,hv,he⟩ := three h (by omega)
  exact ⟨v,he,hv,by omega⟩

theorem eight (x : ℤ) : x^2 % 8=1 ∧ x % 2=1 ∨ x^2 % 8=0 ∨ x^2 % 8=4 := by
  rw [sq,Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (8:ℤ)≠0)
  have hh := Int.emod_lt_of_pos x (by decide : (0:ℤ)<8)
  generalize hx : x % 8=j at *
  interval_cases j <;> norm_num <;> omega

theorem odd_coordinates (h : v.mass % 8=3) : v.x % 2=1 ∧ v.y % 2=1 ∧ v.z % 2=1 := by
  have := eight v.x
  have := eight v.y
  have := eight v.z
  unfold V.mass at h
  omega

theorem odd_sq_rep {x : ℤ} (h : x % 2=1) (m : ℕ) :
    ∃ i : ℕ, ((triangle i/m:ℕ):ℤ) = x^2/(8*(m:ℤ)) := by
  have he : x.natAbs % 2=1 := by omega
  let i := x.natAbs/2
  have hi : x.natAbs = 2*i+1 := by dsimp only [i];omega
  have hc : x^2=((x.natAbs:ℤ))^2 := by rw [Int.natCast_natAbs,sq_abs]
  have ht : (2*i+1)^2/8 = triangle i := by
    unfold triangle
    rw [show (2*i+1)^2=4*(i*(i+1))+1 by ring]
    omega
  refine ⟨i,?_⟩
  rw [hc,hi,←ht,Nat.div_div_eq_div_mul]
  push_cast
  rfl

theorem hit_rep (h : v.mass % 8=3) (he : hit (8*m) v=n) : Rep m n := by
  obtain ⟨hx,hy,hz⟩ := odd_coordinates h
  obtain ⟨x,h₁⟩ := odd_sq_rep hx m
  obtain ⟨y,h₂⟩ := odd_sq_rep hy m
  obtain ⟨z,h₃⟩ := odd_sq_rep hz m
  refine ⟨x,y,z,?_⟩
  unfold hit at he
  omega

theorem total (M : ℤ) (v : V) :
    v.mass = M*hit M v + (v.x^2 % M+v.y^2 % M+v.z^2 % M) := by
  unfold hit V.mass
  linarith [Int.emod_add_mul_ediv (v.x^2) M,Int.emod_add_mul_ediv (v.y^2) M,
    Int.emod_add_mul_ediv (v.z^2) M]

def Window (M n N : ℤ) := (n+1)*M ≤ N ∧ N < (n+2)*M

theorem Window.miss {n : ℤ} (hw : Window M n v.mass) (hm : 0<M)
    (h : hit M v≠n) : hit M v=n+1 ∨ hit M v=n-1 := by
  have h₁ : M*(hit M v) < M*(n+2) := by
    linarith only [total M v,hw.2,Int.emod_nonneg (v.x^2) hm.ne',
      Int.emod_nonneg (v.y^2) hm.ne',Int.emod_nonneg (v.z^2) hm.ne']
  have h₂ : M*(n-2)<M*(hit M v) := by
    linarith only [total M v,hw.1,Int.emod_lt_of_pos (v.x^2) hm,
      Int.emod_lt_of_pos (v.y^2) hm,Int.emod_lt_of_pos (v.z^2) hm]
  have := lt_of_mul_lt_mul_left h₁ hm.le
  have := lt_of_mul_lt_mul_left h₂ hm.le
  omega

end Triad

namespace Triad

structure Choose (M n L : ℤ) : Prop where
  three : L % 24=11
  five : L % 5=1 ∨ L % 5=4
  lo : (50*n+69)*M≤1250*L
  hi : 1250*L≤(50*n+81)*M

variable {M n L : ℤ}

theorem findL (hm : 7500≤M) (n : ℤ) : ∃ L, Choose M n L := by
  let k := ((50*n+69)*M - 13750)/150000
  have h₁ : 150000*k + 13750 ≤ (50*n+69)*M := by dsimp only [k];omega
  have h₂ : (50*n+69)*M ≤ 150000*k + 163750 := by dsimp only [k];omega
  by_cases h : (50*n+69)*M ≤ 150000*k+73750
  · exact ⟨120*k+59,by constructor <;> first | omega | linarith⟩
  exact ⟨120*k+131,by constructor <;> first | omega | linarith⟩

theorem Choose.window (h : Choose M n L) (hm : 0<M) : Window M n (25*L) := by
  constructor <;> linarith [h.lo,h.hi]

end Triad

/-! The 3–4–5 rotation for modulus two and its lift, following
https://zenodo.org/records/24806380. -/
namespace Triad

private def fits5 (x y : ℤ) := (2*x+y) % 5=0 ∨ (2*x-y) % 5=0

private theorem choosePair (v : V) (h : v.mass % 5≠2 ∧ v.mass % 5≠3) :
    ∃ x y z : ℤ, x^2+y^2+z^2=v.mass ∧ (2*x+y) % 5=0 := by
  have hf (x y z : ℤ) (he : x^2+y^2+z^2=v.mass) (hp : fits5 x y) :
      ∃ a b c : ℤ, a^2+b^2+c^2=v.mass ∧ (2*a+b) % 5=0 := by
    rcases hp with hi|hi
    · exact ⟨x,y,z,he,hi⟩
    exact ⟨x,-y,z,by simpa using he,by omega⟩
  have h₀ (x : ℤ) : x^2 % 5=(x % 5)^2 % 5 := by rw [sq,sq,←Int.mul_emod]
  have hr (x : ℤ) : ∃ i : Fin 5, (i.val:ℤ)=x % 5 := by
    exact ⟨⟨(x % 5).toNat,by omega⟩,by simp;omega⟩
  obtain ⟨x,hx⟩ := hr v.x
  obtain ⟨y,hy⟩ := hr v.y
  obtain ⟨z,hz⟩ := hr v.z
  have ht : ∀ a b c : Fin 5, let i : ℤ := a.val; let j : ℤ := b.val; let k : ℤ := c.val
      (i^2+j^2+k^2) % 5=2 ∨ (i^2+j^2+k^2) % 5=3 ∨
      (2*i+j) % 5=0 ∨ (2*i-j) % 5=0 ∨ (2*j+k) % 5=0 ∨ (2*j-k) % 5=0 ∨
      (2*k+i) % 5=0 ∨ (2*k-i) % 5=0 := by decide +kernel
  have hg : v.mass % 5=((x.val:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2) % 5 := by
    unfold V.mass
    rw [hx,hy,hz]
    have h₁ := h₀ v.x
    have h₂ := h₀ v.y
    have h₃ := h₀ v.z
    omega
  have hs : fits5 v.x v.y ∨ fits5 v.y v.z ∨ fits5 v.z v.x := by
    have hu := ht x y z
    unfold fits5; omega
  rcases hs with ha|ha|ha
  · exact hf v.x v.y v.z rfl ha
  · exact hf v.y v.z v.x (by unfold V.mass;ring) ha
  exact hf v.z v.x v.y (by unfold V.mass;ring) ha

private theorem switch5 {x y : ℤ} (hx : x % 2=1) (hy : y % 2=1) (e : (2*x+y) % 5=0) :
    ∃ a b : ℤ, a^2+b^2=x^2+y^2 ∧ a^2 % 16=(x^2+8) % 16 ∧ b^2 % 16=(y^2+8) % 16 := by
  let a := (3*x+4*y)/5
  let b := (4*x-3*y)/5
  have ha : 5*a=3*x+4*y := by unfold a;omega
  have hb : 5*b=4*x-3*y := by unfold b;omega
  have he : 25*a^2=9*x^2+24*(x*y)+16*y^2 := by
    linear_combination (5*a+3*x+4*y)*ha
  have hf : 25*b^2=16*x^2-24*(x*y)+9*y^2 := by
    linear_combination (5*b+4*x-3*y)*hb
  have ho : (x*y) % 2=1 := by rw [Int.mul_emod,hx,hy];decide
  exact ⟨a,b,by linarith,by omega,by omega⟩

private theorem floorSum {a b c d e n : ℤ}
    (hx : a % 16=1 ∨ a % 16=9) (hy : b % 16=1 ∨ b % 16=9) (hz : c % 16=1 ∨ c % 16=9)
    (h : a+b+c=16*n+11 ∨ a+b+c=16*n+19)
    (h₁ : d % 16=(a+8) % 16) (h₂ : e % 16=(b+8) % 16) (he : d+e=a+b)
    (hi : a/16+b/16+c/16≠n) : d/16+e/16+c/16=n := by
  have h₆ : (a+8) % 16=(a % 16+8) % 16 := by omega
  have h₇ : (b+8) % 16=(b % 16+8) % 16 := by omega
  rcases hx with h₃|h₃ <;> rcases hy with h₄|h₄ <;> rcases hz with h₅|h₅ <;>
    simp only [h₃,h₄] at h₆ h₇ <;> omega

theorem modTwo (n : ℕ) : Rep 2 n := by
  obtain ⟨L,hL,hg⟩ : ∃ L : ℤ, (L=16*n+11 ∨ L=16*n+19) ∧ (L % 5≠2 ∧ L % 5≠3) := by
    by_cases h : (16*(n:ℤ)+11) % 5≠2 ∧ (16*(n:ℤ)+11) % 5≠3
    · exact ⟨_,Or.inl rfl,h⟩
    exact ⟨_,Or.inr rfl,by omega⟩
  obtain ⟨v,_,hv⟩ := three (L:=L) (by omega) (by omega)
  obtain ⟨x,y,z,hxyz,he⟩ := choosePair v (by rw [hv];exact hg)
  rw [hv] at hxyz
  have h₈ : (⟨x,y,z⟩:V).mass % 8=3 := by simp only [V.mass];omega
  by_cases hi : hit 16 ⟨x,y,z⟩=n
  · exact hit_rep h₈ hi
  obtain ⟨hx,hy,hz⟩ := odd_coordinates h₈
  dsimp only at hx hy hz
  obtain ⟨a,b,heq,ha,hb⟩ := switch5 hx hy he
  have bound (u : ℤ) (h : u % 2=1) : u^2 % 16=1 ∨ u^2 % 16=9 := by
    have := eight u
    have hh : u^2 % 2=1 := by rw [sq,Int.mul_emod,h];decide
    omega
  have ha' := bound x hx
  have hb' := bound y hy
  have hc' := bound z hz
  apply hit_rep (v:=⟨a,b,z⟩) (by simp only [V.mass];omega)
  change a^2/16+b^2/16+z^2/16=n
  change x^2/16+y^2/16+z^2/16≠n at hi
  exact floorSum ha' hb' hc' (hxyz.symm ▸ hL) ha hb heq hi

theorem modEighteen (n : ℕ) : Rep 18 n := by
  obtain ⟨x,y,z,he⟩ := modTwo n
  have ht (i : ℕ) : triangle (3*i+1)/18=triangle i/2 := by
    unfold triangle
    rw [show (3*i+1)*(3*i+1+1)=9*(i*(i+1))+2 by ring];omega
  exact ⟨3*x+1,3*y+1,3*z+1,by rw [ht,ht,ht];exact he⟩

end Triad

namespace Triad
variable {m n : ℕ}

theorem one (n : ℕ) : Rep 1 n := by
  obtain ⟨v,_,hv⟩ := three (L:=8*(n:ℤ)+3) (by omega) (by omega)
  have h₈ : v.mass % 8=3 := by omega
  obtain ⟨hx,hy,hz⟩ := odd_coordinates h₈
  have hh (x : ℤ) (h : x % 2=1) : x^2 % 8=1 := by
    have hs : x^2 % 2=1 := by rw [sq,Int.mul_emod,h];decide
    have := eight x
    omega
  apply hit_rep h₈
  change hit 8 v=n
  have he := total 8 v
  rw [hh _ hx,hh _ hy,hh _ hz] at he
  omega

theorem triangle_step (x : ℕ) : triangle (x+1)=triangle x+(x+1) := by
  unfold triangle
  rw [show (x+1)*(x+1+1)=x*(x+1)+2*(x+1) by ring]
  omega

theorem tailTwo (hm : 3 ≤ m) (hn : n≤9) :
    ∃ x y : ℕ, n=triangle x/m+triangle y/m := by
  by_cases h : m<17
  · have ht : ∀ d : Fin 17, ∀ q : Fin 10, d.val<3 ∨
        ∃ i j : Fin 25, q.val=triangle i.val/d.val+triangle j.val/d.val := by decide +kernel
    rcases ht ⟨m,h⟩ ⟨n,by omega⟩ with h'|⟨i,j,he⟩
    · exact False.elim (Nat.not_lt.mpr hm h')
    exact ⟨_,_,he⟩
  have hp : 0 < m := by omega
  have hh : m*n≤triangle m := by
    unfold triangle
    have : 2*(m*n)≤ m*(m+1) := by nlinarith [Nat.mul_le_mul_left m hn]
    omega
  have ex : ∃ j, m*n≤triangle j := ⟨_,hh⟩
  let j := Nat.find ex
  have hj : j ≤ m := Nat.find_min' ex hh
  have hl : m*n ≤ triangle j := Nat.find_spec ex
  have hu : triangle j < (n+1)*m := by
    by_cases hz : j=0
    · rw [hz,show triangle 0=0 from rfl];positivity
    have hi : ¬m*n≤triangle (j-1) := Nat.find_min ex (show j-1<j by omega)
    have he := triangle_step (j-1)
    rw [Nat.sub_add_cancel (by omega : 1≤j)] at he
    nlinarith
  refine ⟨j,0,?_⟩
  rw [show triangle 0=0 from rfl,Nat.zero_div,add_zero]
  exact le_antisymm ((Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm]))
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hu))

theorem start (hm : 0 < m) (hn : n<38*m) : Rep m n := by
  by_cases hl : 3 ≤ m
  · have hh : n*m < triangle (9*m) := by
      unfold triangle
      have : 2*(n*m)+2≤9*m*(9*m+1) := by nlinarith [Nat.mul_lt_mul_of_pos_right hn hm]
      omega
    have ex : ∃ j, n*m<triangle j := ⟨_,hh⟩
    let j := Nat.find ex
    have hj : j≤9*m := Nat.find_min' ex hh
    have ht : n*m < triangle j := Nat.find_spec ex
    have hj' : 1≤j := by
      by_contra! h
      rw [show j=0 by omega,show triangle 0=0 from rfl] at ht
      omega
    let x := j-1
    have h₁ : triangle x ≤ n*m := Nat.le_of_not_gt (Nat.find_min ex (show x<j by dsimp [x];omega))
    have h₂ := triangle_step x
    rw [show x+1=j from Nat.sub_add_cancel hj'] at h₂
    have hq : triangle x/m≤n := Nat.div_le_of_le_mul (by rwa [mul_comm])
    have h₃ : n-9≤triangle x/m := by
      rw [Nat.le_div_iff_mul_le hm,Nat.sub_mul]
      omega
    obtain ⟨y,z,he⟩ := tailTwo hl (show n-triangle x/m≤9 by omega)
    exact ⟨x,y,z,by omega⟩
  rcases show m=1 ∨ m=2 by omega with rfl|rfl
  · exact one n
  exact modTwo n

end Triad

namespace Triad
variable {L : ℤ} {v w : V}

theorem short_impossible (hv : Sphere L v) (f : V → V)
    (h₀ : 0<(f v).mass) (h₁ : (f v).mass<L)
    (ht : ∀ u, Sphere L u → ∀ s t, Sign s → Sign t → ∀ w, swing s t u=sc 3 w →
        swing s t (f u)=sc 3 (f w)) : False := by
  have hf : Stable L (fun u => (H.frame (f u)).ctr) := by
    intro u hu s t hs hi w he
    dsimp only
    rw [H.rot_ctr,H.next_frame hs hi (ht u hu s t hs hi w he),H.scl_ctr]
  obtain ⟨c,hc⟩ := hf.scalar (fun _ _ => H.tr_ctr _) hv
  have he := congrArg H.wt hc
  rw [H.wt_scl,H.wt_ctr_frame,H.wt_ctr_frame,hv.mass] at he
  by_cases h : c=0
  · rw [h] at he
    nlinarith
  have hg : 1≤c^2 := by nlinarith
  have hq := mul_le_mul_of_nonneg_right hg (sq_nonneg L)
  nlinarith

theorem short_cut {m n b s : ℤ} (hm : 0 < m) (hn : 14*m≤n)
    (hb : 0≤b) (hs : s=1 ∨ s=3) (he : s^2*L=8*(m*n+b)+3) :
    12*m^2<L := by
  have h := mul_le_mul_of_nonneg_left hn hm.le
  rcases hs with rfl | rfl <;> nlinarith

end Triad

end A256544ProblemProof
