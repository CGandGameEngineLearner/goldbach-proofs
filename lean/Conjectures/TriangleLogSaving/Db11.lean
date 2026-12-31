import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.TriangleLogSaving.Gv03.Progress
import Conjectures.TriangleLogSaving.Dc04

/- SPDX-License-Identifier: Apache-2.0
The next fourteen sections reuse the verified DA09 construction by @allezgavin,
goldbach-proofs commit 7ac7d8984f, lean/Conjectures/TriangleLogSaving/Da09/.
They are combined with local scopes, imports consolidated and spacing normalized.
The argument specific to DB11 begins at the end of these sections. -/

-- Da09.Defs
section
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

def sg (N : ℕ) := 2 * ∏ p ∈ (Icc 3 N).filter Nat.Prime,
    (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)

def box (Y : ℕ) (u v : ℝ) := (Icc 2 Y).filter fun (p : ℕ) => p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) < v

def band (Y : ℕ) (h U : ℝ) := box Y U ((1+h)*U)

def arcs (Y N : ℕ) (h U V : ℝ) :=
    ((band Y h U) ×ˢ (band Y h V)).filter fun e => (N-e.1*e.2).Prime

def net (Y N : ℕ) (h : ℝ) (P : ℕ → ℝ) (i : ℕ) := arcs Y N h (P i) (P (i+1))

def fine (N : ℕ) :=
  let I := (Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
  let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
  R.filter fun x => ¬∃ r : ℕ, r^2 = x

def gold (N : ℕ) := (fine N).filter Nat.Prime

structure Chain (Y N K D : ℕ) (h : ℝ) (P : ℕ → ℝ) : Prop where
  depth : 1 ≤ K
  big : 1024 ≤ Y
  nearN : Y ≤ N
  farN : 4*N ≤ 5*Y
  even : Even N
  pos : 0 < h
  tiny : h ≤ 1/100
  root : 2^(K-1)*(N/2) ≤ D^2
  root' : D^2 < 2^K*(N/2)
  low : 2*D < N/2
  sizes : ∀ i ≤ 2*K+1, 100 ≤ P i ∧ (Y:ℝ) ≤ (P i)^4 ∧ (1+h)*P i ≤ Y ∧ (N:ℝ) < (P i)^3
  bands : ∀ i ≤ 2*K+1, ∀ p ∈ band Y h (P i), D < p ↔ i = 0 ∨ i = 2*K+1
  apart : ∀ i ≤ 2*K+1, ∀ j ≤ 2*K+1, i ≠ j → Disjoint (band Y h (P i)) (band Y h (P j))
  rect : ∀ i ≤ 2*K, (N:ℝ)/4 ≤ P i * P (i+1) ∧ ((1+h)*P i)*((1+h)*P (i+1)) ≤ (N:ℝ)/2

end Lad
end
end

-- Da09.Bill
section
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

def amt (Y N p : ℕ) (V v : ℝ) :=
  ∑ q ∈ (box Y V v).filter (fun q => (N-p*q).Prime), log q * log (N-p*q : ℕ)

def Fit (Y N H : ℕ) : Prop :=
  ∀ U V u v : ℝ, 0 < U → 0 < V → (Y:ℝ) ≤ U^4 → (Y:ℝ) ≤ V^4 →
    U ≤ u → u ≤ 2*U → V ≤ v → v ≤ 2*V → (Y:ℝ)/8 ≤ U*V → u*v ≤ 2*(Y:ℝ)/3 →
    (∑ p ∈ box Y U u, |amt Y N p V v - sg N * (v-V)|) ≤ U*V/log Y^H

def wt (N : ℕ) (e : ℕ × ℕ) := log e.1 * (log e.2 * log (N-e.1*e.2 : ℕ))
def freq (Y : ℕ) (h U : ℝ) (S : Set ℕ) := (∑ p ∈ (band Y h U).filter (· ∈ S), log p)/U
def src (Y N : ℕ) (h U V : ℝ) (S : Set ℕ) :=
  ∑ e ∈ (arcs Y N h U V).filter (fun e => e.1 ∈ S), wt N e
def cost (Y N : ℕ) (h U V : ℝ) (S T : Set ℕ) :=
  ((arcs Y N h U V).filter (fun e => e.1 ∈ S ∧ e.2 ∉ T)).card
variable {Y N K D H : ℕ} {h U V : ℝ} {P : ℕ → ℝ}

theorem src_eq (Y N : ℕ) (h U V : ℝ) (S : Set ℕ) :
    src Y N h U V S = ∑ p ∈ (band Y h U).filter (· ∈ S),
      log p * amt Y N p V ((1+h)*V) := by
  rw [src,arcs,filter_filter,sum_filter,sum_product,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [amt,sum_filter,mul_sum]
  by_cases hp : p ∈ S
  · simp only [hp,and_true,↓reduceIte,band,wt,mul_ite,mul_zero]
  · simp [hp]

theorem bill (g : Fit Y N H) (hl : 1 ≤ log Y) (S : Set ℕ)
    (hh : 0 < h) (ht : h ≤ 1/100) (hu : 100 ≤ U) (hv : 100 ≤ V)
    (hyu : (Y:ℝ) ≤ U^4) (hyv : (Y:ℝ) ≤ V^4) (h1 : (Y:ℝ)/8 ≤ U*V)
    (h2 : ((1+h)*U)*((1+h)*V) ≤ 2*(Y:ℝ)/3) :
    |src Y N h U V S - sg N * h * (U*V) * freq Y h U S| ≤ log Y * (U*V / log Y^H) := by
  have hU : 0 < U := by linarith
  have hV : 0 < V := by linarith
  have hn := g U V _ _ hU hV hyu hyv (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) h1 h2
  rw [src_eq,freq,show sg N * h * (U*V) * ((∑ p ∈ (band Y h U).filter (· ∈ S), log p) / U) =
    (∑ p ∈ (band Y h U).filter (· ∈ S), log p) * (sg N * ((1+h)*V-V)) by field_simp;ring,
    sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by linarith))
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset (· ∈ S) (band Y h U)) (fun _ _ _ => mul_nonneg (by linarith) (abs_nonneg _)))
  intro p hp
  obtain ⟨hdy,htp⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hdp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  rw [← mul_sub,abs_mul,abs_of_nonneg (log_nonneg hdp)]
  exact mul_le_mul_of_nonneg_right (log_le_log (by linarith) (Nat.cast_le.mpr htp)) (abs_nonneg _)

end Lad
end
end

-- Da09.Pay
section
open Finset Real
open scoped Classical
namespace Lad

theorem pay {Y N : ℕ} (hy : 1024 ≤ Y) (hn : 4*N ≤ 5*Y) (h U V : ℝ) (S T : Set ℕ) :
    src Y N h U V S - src Y N h V U T ≤ cost Y N h U V S T * (2*log Y)^3 := by
  have swap : src Y N h V U T =
      ∑ e ∈ (arcs Y N h U V).filter (fun e => e.2 ∈ T), wt N e := by
    unfold src
    refine sum_bij (fun e _ => e.swap) ?_ (fun _ _ _ _ he => Prod.swap_injective he) ?_ ?_
    · rintro ⟨p,q⟩ he
      simpa [arcs, mul_comm, and_comm, and_assoc, and_left_comm] using he
    · rintro ⟨p,q⟩ he
      exact ⟨(q,p),by simpa [arcs, mul_comm, and_comm, and_assoc, and_left_comm] using he,rfl⟩
    · rintro ⟨p,q⟩ _
      simp [wt, mul_comm, mul_left_comm]
  have bound (x : ℕ) (hl : 2 ≤ x) (hu : x ≤ Y^2) :
      0 ≤ log x ∧ log x ≤ 2 * log Y := by
    have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    refine ⟨log_nonneg hx, ?_⟩
    have H := log_le_log (by linarith : (0:ℝ) < x) (Nat.cast_le (α := ℝ) |>.mpr hu)
    simpa [log_pow] using H
  have hY : 2*Y ≤ Y^2 := by nlinarith
  rw [swap, src, cost, ← nsmul_eq_mul, ← sum_const, sum_filter, sum_filter, sum_filter,
    ← sum_sub_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨hab,hp⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp ha).1
  obtain ⟨c,d⟩ := mem_Icc.mp (mem_filter.mp hb).1
  obtain ⟨pa,qa⟩ := bound e.1 a (by omega)
  obtain ⟨pb,qb⟩ := bound e.2 c (by omega)
  obtain ⟨pc,qc⟩ := bound _ hp.two_le (by omega)
  have hw : 0 ≤ wt N e := mul_nonneg pa (mul_nonneg pb pc)
  have hu : wt N e ≤ (2*log Y)^3 := by
    rw [wt, pow_succ, pow_two, mul_assoc]
    exact mul_le_mul qa (mul_le_mul qb qc pc (pb.trans qb)) (mul_nonneg pb pc) (pa.trans qa)
  by_cases hs : e.1 ∈ S <;> by_cases ht : e.2 ∈ T <;> simp [hs,ht,hw,hu]

end Lad
end

-- Da09.Cap
section
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

variable {Y N K D H : ℕ} {h U V : ℝ} {P : ℕ → ℝ}

private theorem arith {a b x y L t s q z : ℝ} (hl : 0 ≤ L) (hp : 0 < q)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hb : z ≤ 4*q) (m : ℕ)
    (h1 : |x-s*q*a| ≤ L*(q/L^m)) (h2 : |y-s*q*b| ≤ L*(q/L^m))
    (h3 : x-y ≤ t*(2*L)^3) :
    s*z*a - s*z*b ≤ t*(32*L^3)+2*L*(z/L^m) := by
  have ha := (abs_le.mp h1).1
  have hd := (abs_le.mp h2).2
  have hi := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ t * (2*L)^3 by positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [div_eq_mul_inv] at ha hd ⊢
  linarith only [hi,mul_le_mul_of_nonneg_left ha hz,mul_le_mul_of_nonneg_left hd hz,
    mul_le_mul_of_nonneg_left h3 hz]

theorem billCut (g : Chain Y N K D h P) (hn : Fit Y N H) (hl : 100 ≤ log Y)
    (i : ℕ) (hi : i ≤ 2*K) (A B : Set ℕ) :
    sg N*h*Y*freq Y h (P i) A - sg N*h*Y*freq Y h (P (i+1)) B ≤
      cost Y N h (P i) (P (i+1)) A B * (32*(log Y)^3) + 2*log Y*(Y/(log Y)^H) := by
  obtain ⟨hu,hyu,_⟩ := g.sizes i (by omega)
  obtain ⟨hv,hyv,_⟩ := g.sizes (i+1) (by omega)
  obtain ⟨hm,hp⟩ := g.rect i hi
  have hx : (Y:ℝ)/8 ≤ P i * P (i+1) := by
    have hY : (Y:ℝ) ≤ N := by exact_mod_cast g.nearN
    linarith
  have hr : ((1+h)*P i)*((1+h)*P (i+1)) ≤ 2*(Y:ℝ)/3 := by
    have hN : (4:ℝ)*N ≤ 5*Y := by exact_mod_cast g.farN
    linarith
  have h1 := bill hn (by linarith) A g.pos g.tiny hu hv hyu hyv hx hr
  have h2 := bill hn (by linarith) B g.pos g.tiny hv hu hyv hyu
    (by rwa [mul_comm]) (by rwa [mul_comm])
  rw [mul_comm (P (i+1)) (P i)] at h2
  have h3 := pay g.big g.farN h (P i) (P (i+1)) A B
  apply arith (by linarith) (mul_pos (by linarith : 0 < P i) (by linarith : 0 < P (i+1)))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ H h1 h2 h3
  have hY : (Y:ℝ) ≤ N := by exact_mod_cast g.nearN
  linarith

end Lad
end
end

-- Da09.Tone
section
open Finset
open scoped Classical
noncomputable section
namespace Lad

-- The telescoping product and prime restriction adapt the author’s DB09 Basics.lean.
namespace ToneAux
private def δ (m : ℕ) := 1 - 1/((m:ℝ)-1)^2
private def F (n : ℕ) := (Icc 3 n).filter Nat.Prime
private theorem toneBound (n : ℕ) (hn : 2 ≤ n) :
    ∏ p ∈ Icc 3 n, δ p = n/(2*((n:ℝ)-1)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [δ]
  | succ n hn ih =>
    have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hs : Icc 3 (n+1) = insert (n+1) (Icc 3 n) := by
      ext
      simp only [mem_Icc,mem_insert]
      omega
    rw [hs,prod_insert (by simp),ih,δ]
    push_cast
    rw [add_sub_cancel_right]
    have ht : (0:ℝ) < n-1 := by linarith
    field_simp
    ring

end ToneAux

open ToneAux in
theorem tone (N : ℕ) (hn : 2 ≤ N) :
    let σ := ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)
    1 ≤ sg N ∧ σ ≤ sg N := by
  intro σ
  have hp (p : ℕ) (h : p ∈ Icc 3 N) : 0 ≤ δ p ∧ δ p ≤ 1 := by
    have hr : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp h).1
    have ht : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
    unfold δ
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith)), sub_le_self _ (by positivity)⟩
  have hs : 1 ≤ σ := by
    refine one_le_prod₀ fun p h => ?_
    have hx : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).1
    exact (one_le_div (by linarith : (0:ℝ) < p-2)).mpr (by linarith)
  have he : sg N = 2 * (∏ p ∈ F N, δ p) * σ := by
    rw [sg,prod_mul_distrib,← prod_filter,← mul_assoc,filter_filter]
    rfl
  have hh : F N ⊆ Icc 3 N := filter_subset _ _
  have hi : (∏ p ∈ Icc 3 N, δ p) ≤ ∏ p ∈ F N, δ p := by
    rw [← prod_sdiff hh]
    exact mul_le_of_le_one_left (prod_nonneg (fun p h => (hp p (hh h)).1))
      (prod_le_one₀ (fun p h => (hp p (mem_sdiff.mp h).1).1)
        (fun p h => (hp p (mem_sdiff.mp h).1).2))
  rw [toneBound _ hn] at hi
  have hm : (2:ℝ) ≤ N := by exact_mod_cast hn
  have ht : (1:ℝ)/2 ≤ (N:ℝ)/(2*(N-1)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsg : σ ≤ sg N := by
    rw [he]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  exact ⟨hs.trans hsg,hsg⟩

end Lad
end
end

-- Da09.Series
section
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

variable {Y N K D H : ℕ} {h : ℝ} {P : ℕ → ℝ}

private theorem numer {L h s u Y : ℝ} (H : ℕ) (hL : 100 ≤ L)
    (hs : 1 ≤ s) (hh : 0 < h) (hy : 0 ≤ Y) (hu : u ≤ 3*L)
    (hk : 24*L^2 ≤ h^2*L^H) :
    u * (2*L*(Y/L^H)) ≤ s*h^2*Y/4 := by
  have h0 : 0 < L := by linarith
  have hx : u * (2*L) * 4 ≤ s*h^2*L^H := by
    have hz := mul_le_mul_of_nonneg_left hs (show 0 ≤ h^2*L^H by positivity)
    nlinarith
  rw [← mul_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4)).mpr
  linarith only [mul_le_mul_of_nonneg_right hx hy]

theorem funds (g : Chain Y N K D h P) (hn : Fit Y N H) (hl : 100 ≤ log Y)
    (hk : (K:ℝ) ≤ log Y) (ha : 24*(log Y)^2 ≤ h^2*(log Y)^H)
    (h0 : h/2 ≤ freq Y h (P 0) Set.univ)
    (k : ℕ) (hb : (k:ℝ)*128*(log Y)^3 ≤ sg N*h^2*Y)
    (U : ℕ → Set ℕ) (hs : U 0 = Set.univ) (ht : U (2*K+1) = ∅) :
    k ≤ ∑ i ∈ range (2*K+1),
      ((net Y N h P i).filter (fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1))).card := by
  let f := fun i => sg N*h*Y*freq Y h (P i) (U i)
  let b := fun i => cost Y N h (P i) (P (i+1)) (U i) (U (i+1))
  have hu : (∑ i ∈ range (2*K+1), (f i - f (i+1))) ≤
      ∑ i ∈ range (2*K+1), ((b i:ℝ)*(32*(log Y)^3)+2*log Y*(Y/(log Y)^H)) := by
    exact sum_le_sum fun i hi => billCut g hn hl i (Nat.le_of_lt_succ (mem_range.mp hi)) _ _
  have hf : f (2*K+1) = 0 := by simp [f,ht,freq]
  rw [sum_range_sub',hf,sub_zero,sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul] at hu
  have hT := (tone N (by have := g.big; have := g.nearN; omega)).1
  have hu' : ((2*K+1:ℕ):ℝ) ≤ 3*log Y := by push_cast;linarith
  have hnum := numer H hl hT g.pos (Nat.cast_nonneg Y) hu' ha
  have hsize : sg N*h*Y*(h/2) ≤ f 0 := by
    unfold f
    rw [hs]
    exact mul_le_mul_of_nonneg_left h0
      (mul_nonneg (mul_nonneg (by linarith) g.pos.le) (Nat.cast_nonneg _))
  change k ≤ ∑ i ∈ range (2*K+1), b i
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum]
  apply le_of_mul_le_mul_right _ (show 0 < (log Y)^3 by exact pow_pos (by linarith) _)
  linarith only [hu,hnum,hb,hsize]

end Lad
end
end

-- Da09.Scale
section
namespace Lad

private theorem scaleCube {K : ℕ} {h V n : ℝ} (hh : 0 < h) (hs : h ≤ 1/100000)
    (hp : 0 < n) (hv : 0 ≤ V) (he : V^2 * 2^K = n)
    (hm : (8:ℝ)^K * (1+10000*h) ≤ n) : n < ((1-150*h)*V)^3 := by
  have hb : 1-900*h ≤ (1-150*h)^6 := by
    have b := one_add_mul_le_pow (show -2 ≤ -(150*h) by linarith) 6
    norm_num at b
    linarith
  have hc : 1 < (1-150*h)^6 * (1+10000*h) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hb (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right hs hh.le]
  have hd : V^6 * 8^K = n^3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, mul_comm 3 K, pow_mul]
    rw [show V^6 = (V^2)^3 by ring, ← mul_pow, he]
  have hf : (8:ℝ)^K < (1-150*h)^6 * n := by
    calc
      _ < 8^K * ((1-150*h)^6 * (1+10000*h)) := lt_mul_of_one_lt_right (by positivity) hc
      _ = (1-150*h)^6 * (8^K * (1+10000*h)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  by_contra! hbad
  have hp' : 0 ≤ 1-150*h := by linarith
  have hg := pow_le_pow_left₀ (by positivity) hbad 2
  have hi := mul_lt_mul_of_pos_left hf (show 0 < n^2 by positivity)
  have hj := mul_le_mul_of_nonneg_right hg (show 0 ≤ (8:ℝ)^K by positivity)
  linarith only [hi, hj, congrArg (fun z => (1-150*h)^6*z) hd]

theorem scale {Y N K : ℕ} {h : ℝ} (hk : 1 ≤ K) (hy : 1024 ≤ Y)
    (hn : Y ≤ N) (hu : 4*N ≤ 5*Y) (he : Even N)
    (hh : 0 < h) (hs : h*K ≤ 1/100000)
    (hm : (8:ℝ)^K * (1+10000*h) ≤ N) (hz : 100000000 ≤ Y) (ht : 1 ≤ h^4 * Y) :
    ∃ (V d : ℝ) (D : ℕ), 200 ≤ V ∧ d = 2^(K-1)*V ∧ d ≤ D ∧ (D:ℝ) ≤ d+1 ∧
    V*d = (N:ℝ)/2 ∧ (Y:ℝ) ≤ (V/2)^4 ∧ 1 ≤ h*V ∧ (N:ℝ) < ((1-150*h)*V)^3 ∧
    2^(K-1)*(N/2) ≤ D^2 ∧ D^2 < 2^K*(N/2) ∧ 2*D < N/2 := by
  have hn' : (Y:ℝ) ≤ N := by
    have hwin : Y ≤ N ∧ 4*N ≤ 5*Y := ⟨hn, hu⟩
    exact_mod_cast hwin.1
  have hz' : (100000000:ℝ) ≤ Y := by exact_mod_cast hz
  have hp : 0 < (N:ℝ) := by
    have hY : 0 < Y := lt_of_lt_of_le (by decide) hy
    have hN : 0 < N := hY.trans_le hn
    exact_mod_cast hN
  have hs' : h ≤ 1/100000 :=
    (le_mul_of_one_le_right hh.le (show (1:ℝ) ≤ K by exact_mod_cast hk)).trans hs
  let V := Real.sqrt (N / (2:ℝ)^K)
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  have hv2 : V^2 * 2^K = (N:ℝ) := by
    unfold V
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hc := scaleCube hh hs' hp hv hv2 hm
  have hv3 : (N:ℝ) < V^3 := by
    apply hc.trans_le
    apply pow_le_pow_left₀ (mul_nonneg (by linarith) hv)
    exact mul_le_of_le_one_left hv (by linarith)
  have hvb : 200 ≤ V := by
    by_contra! h
    linarith [pow_le_pow_left₀ hv h.le 3]
  have hy4 : (Y:ℝ) ≤ (V/2)^4 := by
    linarith only [hn', hv3, mul_le_mul_of_nonneg_right hvb (show 0 ≤ V^3 by positivity),
      show 0 ≤ V^3 by positivity]
  have hvh : 1 ≤ h*V := by
    by_contra! hbad
    have hb := pow_le_pow_left₀ (by positivity) hbad.le 4
    linarith only [hb, ht, mul_le_mul_of_nonneg_left hy4 (show 0 ≤ h^4 by positivity)]
  let d := 2^(K-1)*V
  let D := ⌈d⌉₊
  have hdl : d ≤ (D:ℝ) := Nat.le_ceil _
  have hd : 200 ≤ d := hvb.trans (le_mul_of_one_le_left hv (one_le_pow₀ (by norm_num)))
  have hdu : (D:ℝ) ≤ d+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ d)).le
  have hK : (2:ℝ)^K = 2^(K-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hprod : V*d = (N:ℝ)/2 := by
    rw [hK] at hv2
    unfold d
    linarith
  have half : ((N/2 : ℕ):ℝ) = N/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.mp he)
  have hd2 : (2:ℝ)^(K-1)*((N/2 : ℕ):ℝ) = d^2 := by
    rw [half, ← hprod]
    unfold d
    ring
  refine ⟨V,d,D,hvb,rfl,hdl,hdu,hprod,hy4,hvh,hc,?_,?_,?_⟩
  · exact_mod_cast hd2.trans_le (pow_le_pow_left₀ (by linarith) hdl 2)
  · have hlt : (D:ℝ)^2 < 2^K*((N/2 : ℕ):ℝ) := by
      rw [hK, mul_right_comm, hd2]
      nlinarith [pow_le_pow_left₀ (by positivity) hdu 2]
    exact_mod_cast hlt
  · have hlt : 2*(D:ℝ) < ((N/2 : ℕ):ℝ) := by
      rw [half, ← hprod]
      nlinarith
    exact_mod_cast hlt

end Lad
end

-- Da09.Rad
section
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

theorem rad {K : ℕ} {h : ℝ} (hk : 1 ≤ K) (hh : 0 < h) (hs : h*K ≤ 1/100000) :
    ∃ r : ℝ, 1+160*h ≤ r ∧ r ≤ 2*(1-200*h) ∧ r^K = (1+200*h)*2^(K-1) := by
  have hr : h ≤ 1/100000 := by
    have ht : (1:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith
  have hlt : 1+160*h ≤ 2*(1-200*h) := by linarith
  have hf : Continuous fun x : ℝ => x^K := by fun_prop
  suffices hs : (1+200*h)*2^(K-1) ∈ (fun x : ℝ => x^K) '' Set.Icc (1+160*h) (2*(1-200*h)) by
    obtain ⟨x,hx,he⟩ := hs
    exact ⟨x,hx.1,hx.2,he⟩
  apply intermediate_value_Icc hlt hf.continuousOn
  constructor
  · conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
  · rw [mul_pow]
    have ha : 1+200*h ≤ 2*(1-200*h)^K := by
      have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ -(200*h) by linarith) K
      rw [← sub_eq_add_neg] at ht
      linarith
    calc
      _ ≤ 2*(1-200*h)^K*2^(K-1) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by
        have hb : (2:ℝ)^K = 2^(K-1)*2 := by nth_rw 1 [← Nat.sub_add_cancel hk]; rw [pow_succ]
        rw [hb]
        ring
end Lad
end
end

-- Da09.Rect
section
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

theorem rectNum {K N : ℕ} {h V d r : ℝ} (hk : 1 ≤ K) (hh : 0 < h)
    (hs : h*K ≤ 1/100000) (_hv : 200 ≤ V) (hd : d = 2^(K-1)*V)
    (hv1 : V*d = (N:ℝ)/2) (hr1 : 1+160*h ≤ r) (hr2 : r ≤ 2*(1-200*h))
    (hr3 : r^K = (1+200*h)*2^(K-1)) (a b : ℕ) (hab : a+b=K ∨ a+b+1=K) :
    let A := (1-150*h)*V*r^a
    let B := (1-130*h)*V*r^b
    (N:ℝ)/4 ≤ A*B ∧ ((1+h)*A)*((1+h)*B) ≤ (N:ℝ)/2 := by
  intro A B
  have hr : h ≤ 1/100000 := by
    have ht : (1:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith
  let z := (1-150*h)*(1-130*h)*(1+200*h)
  have ht : 1-200*h ≤ z ∧ z ≤ 1-20*h := by
    have ht0 : 1-280*h ≤ (1-150*h)*(1-130*h) := by nlinarith
    have ht1 : (1-150*h)*(1-130*h) ≤ 1-270*h := by nlinarith
    unfold z
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ht0 (show 0 ≤ 1+200*h by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_right ht1 (show 0 ≤ 1+200*h by positivity)]
  have ht2 : (1+h)^2*z ≤ 1 := by
    have ht3 : (1+h)^2 ≤ 1+3*h := by nlinarith
    nlinarith [mul_le_mul ht3 ht.2 (by linarith) (by positivity)]
  let m := if a+b=K then (1:ℝ) else r
  have hm : 1 ≤ m ∧ m ≤ 2*(1-200*h) := by dsimp [m];split <;> constructor <;> linarith
  have he : r^a*r^b*m = r^K := by
    rw [← pow_add]
    unfold m
    split
    · rename_i h';rw [h',mul_one]
    · rw [← pow_succ,hab.resolve_left (by assumption)]
  have hu : A*B*m = z*((N:ℝ)/2) := by
    rw [← hv1,hd]
    dsimp [A,B,z]
    linear_combination ((1-150*h)*(1-130*h)*V^2) * (he.trans hr3)
  have hp : 0 < m := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [hu]
    linarith only [mul_le_mul_of_nonneg_right (show m ≤ 2*z by linarith) (Nat.cast_nonneg (α := ℝ) N)]
  · apply le_of_mul_le_mul_right _ hp
    rw [show (1+h)*A*((1+h)*B)*m = (1+h)^2*(A*B*m) by ring,hu,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ht2.trans hm.1) (by positivity) |>.trans_eq (mul_comm _ _)

end Lad
end
end

-- Da09.Ratio
section
namespace Lad

private theorem ratioSep {h V r : ℝ} (hh : 0 < h) (hs : h ≤ 1/100000)
    (hv : 200 ≤ V) (hr : 1+160*h ≤ r) {a b : ℕ} {c e : ℝ}
    (hc : c = 1-150*h ∨ c = 1-130*h) (he : e = 1-150*h ∨ e = 1-130*h)
    (hab : a < b ∨ a = b ∧ c < e) :
    (1+h)*(c*V*r^a) ≤ e*V*r^b := by
  have hr' : 1 ≤ r := by linarith
  have hv' : 0 < V := by linarith
  have he' : 0 < e := by rcases he with h | h <;> linarith
  rcases hab with hab | ⟨rfl, hce⟩
  · have hx : (1+h)*c ≤ e*r := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hr he'.le)
      rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;>
        nlinarith [mul_le_mul_of_nonneg_right hs hh.le]
    calc
      _ = (1+h)*c*(V*r^a) := by ring
      _ ≤ e*r*(V*r^a) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = e*V*r^(a+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' hab) (by positivity)
  · have hx : (1+h)*c ≤ e := by
      rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;> nlinarith
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hv'.le) (by positivity)

private theorem ratioRange {K : ℕ} {h V d r : ℝ} (hh : 0 < h) (hs : h ≤ 1/100000)
    (hv : 200 ≤ V) (hd : d = 2^(K-1)*V) (ht : 1 ≤ h*V)
    (hr : 1+160*h ≤ r) (hr3 : r^K = (1+200*h)*2^(K-1))
    {a : ℕ} {c : ℝ} (ha : a ≤ K) (hc : c = 1-150*h ∨ c = 1-130*h) :
    (1-150*h)*V ≤ c*V*r^a ∧ (1+h)*(c*V*r^a) ≤ 2*d ∧
      (a = K → d+1 < c*V*r^a) ∧ (a ≠ K → (1+h)*(c*V*r^a) ≤ d) := by
  have hr' : 1 ≤ r := by linarith
  have hv' : 0 < V := by linarith
  have hc' : 0 < c := by rcases hc with h | h <;> linarith
  have hdv : V ≤ d := by
    rw [hd]
    exact le_mul_of_one_le_left hv'.le (one_le_pow₀ (by norm_num))
  have hd' : 0 < d := by linarith
  have he : c*V*r^K = c*(1+200*h)*d := by rw [hr3, hd]; ring
  have hb : (1+2*h)*d ≤ c*V*r^K ∧ c*V*r^K ≤ (1+70*h)*d := by
    rw [he]
    constructor <;> apply mul_le_mul_of_nonneg_right _ hd'.le <;>
      rcases hc with rfl | rfl <;> nlinarith [mul_le_mul_of_nonneg_right hs hh.le]
  have hu : (1+h)*(c*V*r^K) ≤ (1+160*h)*d := by
    refine (mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ 1+h)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hd'.le
    nlinarith [mul_le_mul_of_nonneg_right hs hh.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ c*V) (one_le_pow₀ hr'))
    apply mul_le_mul_of_nonneg_right _ hv'.le
    rcases hc with rfl | rfl <;> linarith
  · refine le_trans ?_ (hu.trans (mul_le_mul_of_nonneg_right (by linarith) hd'.le))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr' ha) (by positivity)) (by positivity)
  · rintro rfl
    exact lt_of_lt_of_le (by nlinarith [mul_le_mul_of_nonneg_left hdv hh.le]) hb.1
  · intro hne
    apply le_of_mul_le_mul_right _ (by linarith : 0 < r)
    calc
      _ = (1+h)*(c*V*r^(a+1)) := by ring
      _ ≤ (1+h)*(c*V*r^K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr' (by omega)) (by positivity)) (by positivity)
      _ ≤ (1+160*h)*d := hu
      _ ≤ d*r := by rw [mul_comm d]; exact mul_le_mul_of_nonneg_right hr hd'.le

theorem geom {Y N K D : ℕ} {h V d : ℝ} (hk : 1 ≤ K) (hy : 1024 ≤ Y)
    (hn : Y ≤ N) (hu : 4*N ≤ 5*Y) (he : Even N)
    (hh : 0 < h) (hs : h*K ≤ 1/100000) (hv : 200 ≤ V)
    (hd : d = 2^(K-1)*V) (hl : d ≤ D) (hr : (D:ℝ) ≤ d+1)
    (hv1 : V*d = (N:ℝ)/2) (hv2 : (Y:ℝ) ≤ (V/2)^4) (ht : 1 ≤ h*V)
    (hv3 : (N:ℝ) < ((1-150*h)*V)^3)
    (hD : 2^(K-1)*(N/2) ≤ D^2) (hD' : D^2 < 2^K*(N/2)) (h2 : 2*D < N/2) :
    ∃ P : ℕ → ℝ, Chain Y N K D h P := by
  obtain ⟨r, hr1, hr2, hr3⟩ := rad hk hh hs
  have htiny : h ≤ 1/100000 := by
    have : (1:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith
  let a (i : ℕ) := if i % 2 = 0 then K-i/2 else i/2
  let c (i : ℕ) := if i % 2 = 0 then 1-130*h else 1-150*h
  let P (i : ℕ) := c i*V*r^(a i)
  have hc (i : ℕ) : c i = 1-150*h ∨ c i = 1-130*h := by unfold c; split <;> simp
  have ha (i : ℕ) (hi : i ≤ 2*K+1) : a i ≤ K := by unfold a; split <;> omega
  have ran (i : ℕ) (hi : i ≤ 2*K+1) := ratioRange hh htiny hv hd ht hr1 hr3 (ha i hi) (hc i)
  refine ⟨P, hk, hy, hn, hu, he, hh, by linarith, hD, hD', h2, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hlo, hup, _⟩ := ran i hi
    have hvp : 0 ≤ V := by linarith
    have hhalf : V/2 ≤ (1-150*h)*V := by
      nlinarith [mul_le_mul_of_nonneg_right htiny hvp]
    have hdy : 2*d ≤ Y := by
      have hd' : 0 < d := by rw [hd]; positivity
      have hu' : 4*(N:ℝ) ≤ 5*Y := by exact_mod_cast hu
      nlinarith
    exact ⟨by unfold P; linarith, hv2.trans (pow_le_pow_left₀ (by positivity)
      (hhalf.trans hlo) _), hup.trans hdy,
      hv3.trans_le (pow_le_pow_left₀ (by linarith) hlo _)⟩
  · intro i hi p hp
    obtain ⟨_, _, top, mid⟩ := ran i hi
    obtain ⟨_, _, lo, up⟩ := Finset.mem_filter.mp hp
    have hend : a i = K ↔ i = 0 ∨ i = 2*K+1 := by unfold a; split <;> omega
    rw [← hend]
    constructor
    · intro hdp
      by_contra hne
      have : (p:ℝ) < D := up.trans_le ((mid hne).trans hl)
      exact (not_lt_of_ge hdp.le) (by exact_mod_cast this)
    · intro ht'
      have : (D:ℝ) < p := (hr.trans_lt (top ht')).trans_le lo
      exact_mod_cast this
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨_, _, ilo, iup⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, jlo, jup⟩ := Finset.mem_filter.mp hq
    have ns (u v : ℕ) (hu' : (p:ℝ) < (1+h)*P u) (hv' : P v ≤ p) :
        ¬(a u < a v ∨ a u = a v ∧ c u < c v) := by
      intro hlt
      exact (not_lt_of_ge hv') (hu'.trans_le (ratioSep hh htiny hv hr1 (hc u) (hc v) hlt))
    have h1 := ns i j iup jlo
    have h2' := ns j i jup ilo
    have hae : a i = a j := by omega
    have hce : c i = c j := le_antisymm (le_of_not_gt fun h' => h2' (.inr ⟨hae.symm,h'⟩))
      (le_of_not_gt fun h' => h1 (.inr ⟨hae,h'⟩))
    unfold c at hce
    unfold a at hae
    split_ifs at hce hae <;> first | omega | linarith
  · intro i hi
    have hrn := rectNum hk hh hs hv hd hv1 hr1 hr2 hr3
    by_cases he' : i % 2 = 0
    · have ho : (i+1) % 2 ≠ 0 := by omega
      have hm := hrn (a (i+1)) (a i) (by unfold a; rw [ite_eq_right ho, ite_eq_left he']; omega)
      rw [mul_comm (P i), mul_comm ((1+h)*P i)]
      simpa only [P, c, ite_eq_right ho, ite_eq_left he'] using hm
    · have ho : (i+1) % 2 = 0 := by omega
      have hm := hrn (a i) (a (i+1)) (by unfold a; rw [ite_eq_right he', ite_eq_left ho]; omega)
      simpa only [P, c, ite_eq_right he', ite_eq_left ho] using hm

end Lad
end

-- Da09.Flow
section
open Finset
open scoped Classical

namespace Lad

-- Adapted from the author’s DB03 flow proof for directed unit capacities.

variable {α V : Type}

private inductive Reach (E : Finset α) (l r : α → V) (s : V) (f : α → ℝ) : V → Prop
  | start : Reach E l r s f s
  | fw (e : α) (he : e ∈ E) (hf : f e ≠ 1) (prev : Reach E l r s f (l e)) :
      Reach E l r s f (r e)
  | bw (e : α) (he : e ∈ E) (hf : f e ≠ 0) (prev : Reach E l r s f (r e)) :
      Reach E l r s f (l e)

private def Good (E : Finset α) (l r : α → V) (s t : V) (f : α → ℝ) (k : ℕ)
    (U : Set V) (v : V) : Prop :=
  ∃ g : α → ℝ, (∀ e ∈ E, g e ∈ ({0,1} : Set ℝ)) ∧
    (∀ h : V → ℝ, ∑ e ∈ E, g e * (h (l e) - h (r e)) =
      k * (h s - h t) + (h s - h v)) ∧
    ∀ e ∈ E, g e ≠ f e → l e ∈ U ∧ r e ∈ U

private theorem extendFlow {E : Finset α} {l r : α → V} {s t : V} {f : α → ℝ} {k : ℕ}
    (e : α) (he : e ∈ E) (x y : V) (a : ℝ)
    (ha : f e + a ∈ ({0,1} : Set ℝ))
    (hd : ∀ h : V → ℝ, a * (h (l e) - h (r e)) = h x - h y)
    (hr : (l e = x ∧ r e = y) ∨ (r e = x ∧ l e = y))
    (ih : ∃ U : Set V, x ∈ U ∧ ∀ v ∈ U, Good E l r s t f k U v) :
    ∃ U : Set V, y ∈ U ∧ ∀ v ∈ U, Good E l r s t f k U v := by
  obtain ⟨U,hx,hU⟩ := ih
  by_cases hy : y ∈ U
  · exact ⟨U,hy,hU⟩
  refine ⟨insert y U, Set.mem_insert _ _, ?_⟩
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · obtain ⟨g,hg,hg',hc⟩ := hU x hx
    have eq : g e = f e := by
      by_contra hn
      obtain ⟨hl,hr'⟩ := hc e he hn
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact hy hr'
      · exact hy hl
    refine ⟨fun i => g i + if i = e then a else 0, ?_, ?_, ?_⟩
    · intro i h
      by_cases h' : i = e
      · subst i
        simpa [eq] using ha
      · simpa [h'] using hg i h
    · intro h
      simp only [add_mul, sum_add_distrib, hg', ite_mul, zero_mul, sum_ite_eq', he,
        ite_true, hd]
      ring
    · intro i h ne
      by_cases h' : i = e
      · subst i
        rcases hr with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2,hx]
      · obtain ⟨h1,h2⟩ := hc i h (by simpa [h'] using ne)
        exact ⟨Set.mem_insert_of_mem _ h1, Set.mem_insert_of_mem _ h2⟩
  · obtain ⟨g,hg,hg',hc⟩ := hU v hv
    refine ⟨g,hg,hg',fun i h ne => ?_⟩
    obtain ⟨h1,h2⟩ := hc i h ne
    exact ⟨Set.mem_insert_of_mem _ h1, Set.mem_insert_of_mem _ h2⟩

private theorem flow {α V : Type} (E : Finset α) (l r : α → V) (s t : V) (hst : s ≠ t)
    (k : ℕ) (hc : ∀ U : Set V, s ∈ U → t ∉ U →
      k ≤ (E.filter fun e => l e ∈ U ∧ r e ∉ U).card) :
    ∃ f : α → ℝ, (∀ e ∈ E, f e ∈ ({0,1} : Set ℝ)) ∧
      ∀ h : V → ℝ, ∑ e ∈ E, f e * (h (l e) - h (r e)) = k * (h s - h t) := by
  have _ := hst
  induction k with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨f,hf,hi⟩ := ih fun U hs ht => Nat.le_of_succ_le (hc U hs ht)
    let R : Set V := {v | Reach E l r s f v}
    have hs : s ∈ R := Reach.start
    have ht : t ∈ R := by
      by_contra hn
      let h : V → ℝ := fun x => if x ∈ R then 1 else 0
      have eq : ∑ e ∈ E, f e * (h (l e) - h (r e)) =
          ∑ e ∈ E.filter (fun e => l e ∈ R ∧ r e ∉ R), (1 : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun e he => ?_
        by_cases hl : l e ∈ R <;> by_cases hr : r e ∈ R
        · simp [h,hl,hr]
        · have h1 : f e = 1 := by
            by_contra ne
            exact hr (Reach.fw e he ne hl)
          simp [h,hl,hr,h1]
        · have h1 : f e = 0 := by
            by_contra ne
            exact hl (Reach.bw e he ne hr)
          simp [h,hl,hr,h1]
        · simp [h,hl,hr]
      rw [hi] at eq
      have eq' : k = (E.filter fun e => l e ∈ R ∧ r e ∉ R).card := by
        simpa [h, hs, hn] using eq
      exact Nat.not_succ_le_self k (eq'.symm ▸ hc R hs hn)
    have reach (v : V) (hv : Reach E l r s f v) :
        ∃ U : Set V, v ∈ U ∧ ∀ w ∈ U, Good E l r s t f k U w := by
      induction hv with
      | start =>
        refine ⟨{s}, rfl, ?_⟩
        intro w hw
        obtain rfl : w = s := hw
        exact ⟨f,hf,fun h => by simp [hi],fun _ _ ne => (ne rfl).elim⟩
      | fw e he h1 _ prev =>
        refine extendFlow e he (l e) (r e) 1 ?_ (by simp) (.inl ⟨rfl,rfl⟩) prev
        rcases hf e he with ha | ha
        · norm_num [ha]
        · exact (h1 ha).elim
      | bw e he h1 _ prev =>
        refine extendFlow e he (r e) (l e) (-1) ?_ (fun h => by ring) (.inr ⟨rfl,rfl⟩) prev
        rcases hf e he with ha | ha
        · exact (h1 ha).elim
        · change f e = 1 at ha
          norm_num [ha]
    obtain ⟨U,hU,hu⟩ := reach t ht
    obtain ⟨g,hg,hg',_⟩ := hu t hU
    refine ⟨g,hg,fun h => ?_⟩
    rw [hg', Nat.cast_succ, add_mul, one_mul]


private def vertex (r i p : ℕ) : ℕ × ℕ :=
  (i, if i = 0 ∨ i = r+1 then 0 else p)

private theorem directed (r : ℕ) (E : ℕ → Finset (ℕ × ℕ)) (k : ℕ)
    (hc : ∀ U : ℕ → Set ℕ, U 0 = Set.univ → U (r+1) = ∅ →
      k ≤ ∑ i ∈ Finset.range (r+1), ((E i).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card) :
    ∃ R : ℕ → Finset (ℕ × ℕ), (∀ i, R i ⊆ E i) ∧
      ∀ h : ℕ × ℕ → ℝ, (∑ i ∈ range (r+1), ∑ e ∈ R i,
        (h (vertex r i e.1) - h (vertex r (i+1) e.2))) =
        k * (h (0,0) - h (r+1,0)) := by
  let A := (range (r+1)).sigma E
  let l := fun a : Σ _ : ℕ, ℕ × ℕ => vertex r a.1 a.2.1
  let b := fun a : Σ _ : ℕ, ℕ × ℕ => vertex r (a.1+1) a.2.2
  have cut (S : Set (ℕ × ℕ)) (hs : (0,0) ∈ S) (ht : (r+1,0) ∉ S) :
      k ≤ (A.filter fun a => l a ∈ S ∧ b a ∉ S).card := by
    let U := fun i => {p | vertex r i p ∈ S}
    refine (hc U (by ext; simp [U,vertex,hs]) (by ext; simp [U,vertex,ht])).trans ?_
    have cnt {β : Type} (s : Finset β) (P : β → Prop) [DecidablePred P] :
        (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 := by simp
    simp only [cnt, A, sum_sigma, l, b, U, Set.mem_ofPred_eq]
    exact le_rfl
  obtain ⟨f,hf,hg⟩ := flow A l b (0,0) (r+1,0) (by simp) k cut
  refine ⟨fun i => (E i).filter fun e => f ⟨i,e⟩ = 1, fun i => filter_subset _ _, fun h => ?_⟩
  rw [← hg, show A = (range (r+1)).sigma E from rfl, sum_sigma]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_filter]
  refine sum_congr rfl fun e he => ?_
  rcases hf ⟨i,e⟩ (mem_sigma.mpr ⟨hi,he⟩) with hz | ho
  · simp [hz]
  · change f ⟨i,e⟩ = 1 at ho
    simp [ho,l,b]

theorem layers (r : ℕ) (E : ℕ → Finset (ℕ × ℕ)) (k : ℕ)
    (hc : ∀ U : ℕ → Set ℕ, U 0 = Set.univ → U (r+1) = ∅ →
      k ≤ ∑ i ∈ Finset.range (r+1), ((E i).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card) :
    ∃ R : ℕ → Finset (ℕ × ℕ), (∀ i ≤ r, R i ⊆ E i ∧ (R i).card = k) ∧
      ∀ i < r, ∀ p : ℕ, ((R i).filter fun e => e.2 = p).card =
        ((R (i+1)).filter fun e => e.1 = p).card := by
  obtain ⟨R,hr,hh⟩ := directed r E k hc
  refine ⟨R,fun i hi => ⟨hr i,?_⟩,?_⟩
  · let h := fun x : ℕ × ℕ => if x.1 ≤ i then (1 : ℝ) else 0
    have step (j a b : ℕ) : h (vertex r j a) - h (vertex r (j+1) b) =
        if j = i then 1 else 0 := by
      simp only [h,vertex]
      split_ifs <;> first | omega | norm_num
    have H := hh h
    simp only [step] at H
    simp [h, show ¬r+1 ≤ i by omega, mem_range, hi] at H
    exact H
  · intro i hi p
    let h := fun x : ℕ × ℕ => if x.1 = i+1 ∧ x.2 = p then (1 : ℝ) else 0
    have step (j a : ℕ) : h (vertex r j a) =
        if j = i+1 then (if a = p then 1 else 0) else 0 := by
      by_cases he : j = i+1
      · subst j
        simp [h,vertex,show i ≠ r by omega]
      · simp [h,vertex,he]
    have H := hh h
    simp only [sum_sub_distrib, step, Nat.succ.injEq] at H
    symm
    simpa [h, show r ≠ i by omega, mem_range, hi, hi.le, sub_eq_zero] using H

end Lad
end

-- Da09.Product
section
open Finset
namespace Lad

theorem arc_mem {Y N : ℕ} {h : ℝ} {P : ℕ → ℝ} {i : ℕ} {e : ℕ × ℕ} (he : e ∈ net Y N h P i) :
    e.1 ∈ band Y h (P i) ∧ e.2 ∈ band Y h (P (i+1)) :=
  mem_product.mp (mem_filter.mp he).1

private theorem factorEq {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : a.Prime)
    (hd : a ∣ p*q) : a = p ∨ a = q :=
  (ha.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq ha hp).mp
    (Nat.prime_dvd_prime_iff_eq ha hq).mp

private theorem bandEq {Y N K D : ℕ} {h : ℝ} {P : ℕ → ℝ} (g : Chain Y N K D h P)
    {i j a b : ℕ} (hi : i ≤ 2*K+1) (hj : j ≤ 2*K+1)
    (ha : a ∈ band Y h (P i)) (hb : b ∈ band Y h (P j)) (he : a = b) : i = j := by
  by_contra hn
  exact disjoint_left.mp (g.apart i hi j hj hn) (he ▸ ha : b ∈ band Y h (P i)) hb

theorem material {Y N K D : ℕ} {h : ℝ} {P : ℕ → ℝ} (g : Chain Y N K D h P)
    {i : ℕ} (hi : i ≤ 2*K) {e : ℕ × ℕ} (he : e ∈ net Y N h P i) :
    e.1*e.2 ∈ fine N ∧ ¬ (e.1*e.2).Prime ∧ ∀ d : ℕ, 2 ≤ d → d ≤ D →
    (d ∣ e.1*e.2 ↔ d = e.1 ∨ d = e.2) := by
  obtain ⟨ha,hb⟩ := arc_mem he
  obtain ⟨hp,pl,pu⟩ := (mem_filter.mp ha).2
  obtain ⟨hq,ql,qu⟩ := (mem_filter.mp hb).2
  obtain ⟨hl,hu⟩ := g.rect i hi
  obtain ⟨pa,_,_,pc⟩ := g.sizes i (by omega)
  obtain ⟨qa,_,_,qc⟩ := g.sizes (i+1) (by omega)
  have h1 : N ≤ 4*(e.1*e.2) := by
    have H := hl.trans (mul_le_mul pl ql (by linarith) (by positivity))
    exact_mod_cast (show (N:ℝ) ≤ 4*(e.1*(e.2:ℝ)) by linarith)
  have h2 : 2*(e.1*e.2) < N := by
    have H : (e.1:ℝ) * e.2 < ((1+h)*P i)*((1+h)*P (i+1)) := by
      have hpos : 0 < (e.2:ℝ) := by exact_mod_cast hq.pos
      have hpos' : 0 < (1+h)*P i := by linarith
      gcongr
    exact_mod_cast (show 2*(e.1*(e.2:ℝ)) < N by linarith)
  have hpq := Nat.mul_pos hp.pos hq.pos
  have hne : e.1*e.2 ≠ 1 := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  refine ⟨?_,Nat.not_prime_mul hp.ne_one hq.ne_one,?_⟩
  · simp only [fine, mem_filter, mem_Icc]
    refine ⟨⟨⟨⟨by omega,by omega⟩,h1,h2⟩,(mem_filter.mp he).2,?_⟩,?_⟩
    · rcases factorEq hp hq (Nat.minFac_prime hne) (Nat.minFac_dvd _) with hm|hm
      · rw [hm]
        exact_mod_cast pc.trans_le (pow_le_pow_left₀ (by linarith) pl 3)
      · rw [hm]
        exact_mod_cast qc.trans_le (pow_le_pow_left₀ (by linarith) ql 3)
    · rintro ⟨a,hh⟩
      obtain ⟨b,hb'⟩ := hp.dvd_of_dvd_pow (show e.1 ∣ a^2 by rw [hh]; exact dvd_mul_right _ _)
      have eq : e.2 = e.1*b^2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hh,hb']; ring)
      have := bandEq g (by omega) (by omega) ha hb
        ((Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨_,eq⟩)
      omega
  · intro d hd hD
    have small := g.low
    have lt : d < e.1*e.2 := by omega
    constructor
    · rintro ⟨b,eq⟩
      rcases hp.dvd_mul.mp (show e.1 ∣ d*b by rw [← eq]; exact dvd_mul_right _ _) with h|h
      · obtain ⟨a,rfl⟩ := h
        have eq' : e.2 = a*b := Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← mul_assoc])
        rcases (Nat.dvd_prime hq).mp (show a ∣ e.2 from ⟨b,eq'⟩) with h|h
        · exact .inl (by rw [h,mul_one])
        · rw [h] at lt
          exact (lt_irrefl _ lt).elim
      · obtain ⟨a,rfl⟩ := h
        have eq' : e.2 = d*a := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [eq,mul_left_comm])
        exact .inr (((Nat.dvd_prime hq).mp ⟨_,eq'⟩).resolve_left (by omega))
    · rintro (rfl|rfl)
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _

theorem unique {Y N K D : ℕ} {h : ℝ} {P : ℕ → ℝ} (g : Chain Y N K D h P)
    {i j : ℕ} (hi : i ≤ 2*K) (hj : j ≤ 2*K) {e f : ℕ × ℕ}
    (he : e ∈ net Y N h P i) (hf : f ∈ net Y N h P j) (hx : e.1*e.2 = f.1*f.2) : i = j ∧ e = f := by
  obtain ⟨ha,hb⟩ := arc_mem he
  obtain ⟨hc,hd⟩ := arc_mem hf
  have hp := (mem_filter.mp ha).2.1
  rcases factorEq (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 hp
      (by rw [← hx]; exact dvd_mul_right _ _) with h|h
  · exact ⟨bandEq g (by omega) (by omega) ha hc h,
      Prod.ext h (Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← h] at hx))⟩
  · have h' : e.2 = f.1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hx,h,mul_comm])
    have := bandEq g (by omega) (by omega) ha hd h
    have := bandEq g (by omega) (by omega) hb hc h'
    omega

end Lad
end

-- Da09.Exchange
section
open Finset
open scoped Classical
noncomputable section
namespace Lad

private theorem tally (R : ℕ → Finset (ℕ × ℕ)) (f : ℕ → ℕ) (m : ℕ)
    (hu : ∀ i < m, ∀ j < m, ∀ e ∈ R (f i), ∀ a ∈ R (f j),
      e.1*e.2 = a.1*a.2 → i = j ∧ e = a)
    (q : ℕ → Prop) [DecidablePred q] :
    (((range m).biUnion fun i => (R (f i)).image fun e => e.1*e.2).filter q).card =
      ∑ i ∈ range m, ((R (f i)).filter fun e => q (e.1*e.2)).card := by
  let s := fun i => (R (f i)).filter fun e => q (e.1*e.2)
  rw [← card_sigma (range m) s]
  symm
  apply card_bij (fun a _ => a.2.1 * a.2.2)
  · intro a ha
    obtain ⟨hi, he, hq⟩ := (show a.1 ∈ range m ∧ a.2 ∈ R (f a.1) ∧ q (a.2.1*a.2.2) by
      simpa only [mem_sigma, s, mem_filter] using ha)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_, hi, mem_image_of_mem _ he⟩, hq⟩
  · rintro ⟨i,e⟩ he ⟨j,a⟩ ha h
    simp only [mem_sigma, mem_range, s, mem_filter] at he ha
    obtain ⟨rfl, rfl⟩ := hu i he.1 j ha.1 e he.2.1 a ha.2.1 h
    rfl
  · intro x hx
    obtain ⟨hx,hq⟩ := mem_filter.mp hx
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
    obtain ⟨e,heR,rfl⟩ := mem_image.mp he
    exact ⟨⟨i,e⟩, mem_sigma.mpr ⟨hi, mem_filter.mpr ⟨heR,hq⟩⟩, rfl⟩

private theorem matchSum (K : ℕ) (a b : ℕ → ℕ)
    (ha : a 0 = 0) (hb : b (2*K) = 0) (hc : ∀ i < 2*K, b i = a (i+1)) :
    (∑ i ∈ range K, (a (2*i+1) + b (2*i+1))) =
      ∑ i ∈ range (K+1), (a (2*i) + b (2*i)) := by
  rw [sum_add_distrib, sum_add_distrib, sum_range_succ' (fun i => a (2*i)),
    sum_range_succ (fun i => b (2*i)), hb, mul_zero, ha, add_zero, add_zero, add_comm]
  apply congrArg₂ Nat.add
  · exact sum_congr rfl fun i hi => by
      rw [hc _ (by simp at hi; omega), show 2*i+1+1 = 2*(i+1) by omega]
  · exact sum_congr rfl fun i hi => (hc _ (by simp at hi; omega)).symm

theorem exchange {Y N K D : ℕ} {h : ℝ} {P : ℕ → ℝ} (g : Chain Y N K D h P)
    (k : ℕ) (hk : k ≤ (gold N).card) (R : ℕ → Finset (ℕ × ℕ))
    (hr : ∀ i ≤ 2*K, R i ⊆ net Y N h P i ∧ (R i).card = k)
    (hb : ∀ i < 2*K, ∀ p : ℕ, ((R i).filter fun e => e.2 = p).card =
        ((R (i+1)).filter fun e => e.1 = p).card) :
    ∃ S T : Finset ℕ, S ⊆ fine N ∧ T ⊆ fine N ∧ Disjoint S T ∧
      (∀ d ∈ Finset.Icc 1 D, (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card) ∧
      S.card = (K+1)*k ∧ T.card = (K+1)*k ∧ (S.filter Nat.Prime).card = k ∧ (T.filter Nat.Prime).card = 0 := by
  obtain ⟨G,hG,hkG⟩ := exists_subset_card_eq hk
  let F (c m : ℕ) := (range m).biUnion fun i => (R (2*i+c)).image fun e => e.1*e.2
  have inj (c m : ℕ) (hm : ∀ i < m, 2*i+c ≤ 2*K) (q : ℕ → Prop) [DecidablePred q] :
      ((F c m).filter q).card =
        ∑ i ∈ range m, ((R (2*i+c)).filter fun e => q (e.1*e.2)).card := by
    apply tally R (fun i => 2*i+c) m
    intro i hi j hj e he a ha hx
    obtain ⟨hij,hea⟩ := unique g (hm i hi) (hm j hj)
      ((hr _ (hm i hi)).1 he) ((hr _ (hm j hj)).1 ha) hx
    exact ⟨by omega,hea⟩
  have size (c m : ℕ) (hm : ∀ i < m, 2*i+c ≤ 2*K) : (F c m).card = m*k := by
    have H := inj c m hm (fun _ => True)
    simp only [filter_true] at H
    rw [H, sum_congr rfl (g := fun _ => k) (fun i hi => (hr _ (hm i (mem_range.mp hi))).2)]
    simp
  have good (c m : ℕ) (hm : ∀ i < m, 2*i+c ≤ 2*K) (x : ℕ) (hx : x ∈ F c m) :
      x ∈ fine N ∧ ¬ x.Prime := by
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx'
    have H := material g (hm i (mem_range.mp hi)) ((hr _ (hm i (mem_range.mp hi))).1 he)
    exact ⟨H.1,H.2.1⟩
  have ho : ∀ i < K, 2*i+1 ≤ 2*K := by omega
  have ht : ∀ i < K+1, 2*i+0 ≤ 2*K := by omega
  have gp (x : ℕ) (hx : x ∈ G) := mem_filter.mp (show x ∈ (fine N).filter Nat.Prime from hG hx)
  have dis : Disjoint G (F 1 K) := disjoint_left.mpr fun x hx hy =>
    (good _ _ ho x hy).2 (gp x hx).2
  have cs : (G ∪ F 1 K).card = (K+1)*k := by
    rw [card_union_of_disjoint dis, hkG, size _ _ ho]; ring
  have ct := size _ _ ht
  refine ⟨G ∪ F 1 K, F 0 (K+1), union_subset (fun x hx => (gp x hx).1)
    (fun x hx => (good _ _ ho x hx).1), fun x hx => (good _ _ ht x hx).1,
    ?_, ?_, cs, ct, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hg | hs
    · exact (good _ _ ht x hy).2 (gp x hg).2
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hs
    obtain ⟨j,hj,hy'⟩ := mem_biUnion.mp hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx'
    obtain ⟨a,ha,heq⟩ := mem_image.mp hy'
    have hij := (unique g (ht j (mem_range.mp hj)) (ho i (mem_range.mp hi))
      ((hr _ (ht j (mem_range.mp hj))).1 ha) ((hr _ (ho i (mem_range.mp hi))).1 he) heq).1
    omega
  · intro d hd
    obtain ⟨hd1,hdD⟩ := mem_Icc.mp hd
    by_cases h1 : d = 1
    · subst d
      simpa using cs.trans ct.symm
    have hd2 : 2 ≤ d := by omega
    have hg0 : G.filter (fun x => d ∣ x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx hdx
      obtain ⟨hf,hp⟩ := gp x hx
      have he := ((Nat.dvd_prime hp).mp hdx).resolve_left h1
      simp only [fine, mem_filter] at hf
      have hl := hf.1.1.2.1
      have := g.low
      omega
    rw [filter_union, hg0, empty_union, inj _ _ ho, inj _ _ ht]
    let a (i : ℕ) := ((R i).filter fun e => e.1 = d).card
    let b (i : ℕ) := ((R i).filter fun e => e.2 = d).card
    have eq (i : ℕ) (hi : i ≤ 2*K) :
        ((R i).filter fun e => d ∣ e.1*e.2).card = a i + b i := by
      unfold a b
      rw [← card_union_of_disjoint]
      · congr 1
        ext e
        simp only [mem_filter, mem_union]
        by_cases he : e ∈ R i
        · rw [(material g hi ((hr _ hi).1 he)).2.2 d hd2 hdD]
          simp [he, eq_comm]
        · simp [he]
      · apply disjoint_left.mpr
        intro e hL hR
        obtain ⟨he,hl⟩ := mem_filter.mp hL
        have hr' := (mem_filter.mp hR).2
        obtain ⟨hp,hq⟩ := arc_mem ((hr _ hi).1 he)
        rw [hl] at hp
        rw [hr'] at hq
        exact disjoint_left.mp (g.apart i (by omega) (i+1) (by omega) (by omega)) hp hq
    rw [sum_congr rfl (g := fun i => a (2*i+1) + b (2*i+1))
      (fun i hi => eq _ (ho i (mem_range.mp hi))),
      sum_congr rfl (g := fun i => a (2*i+0) + b (2*i+0))
      (fun i hi => eq _ (ht i (mem_range.mp hi)))]
    simp only [add_zero]
    apply matchSum K a b _ _ (fun i hi => hb i hi d)
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      have hm := (arc_mem ((hr 0 (by omega)).1 he)).1
      rw [heq] at hm
      exact (not_lt.mpr hdD) ((g.bands 0 (by omega) d hm).mpr (Or.inl rfl))
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he heq
      have hm := (arc_mem ((hr (2*K) le_rfl).1 he)).2
      rw [heq] at hm
      exact (not_lt.mpr hdD) ((g.bands _ le_rfl d hm).mpr (Or.inr rfl))
  · rw [filter_union, filter_eq_self.mpr (fun x hx => (gp x hx).2),
      filter_eq_empty_iff.mpr (fun x hx => (good _ _ ho x hx).2), union_empty, hkG]
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx => (good _ _ ht x hx).2)

end Lad
end
end

-- Da09.Solve
section
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

theorem run {Y N K H : ℕ} {h : ℝ}
    (hk : 1 ≤ K) (hy : 1024 ≤ Y) (hY : 100000000 ≤ Y) (hn : Y ≤ N) (hu : 4*N ≤ 5*Y)
    (he : Even N) (hh : 0 < h) (hs : h*K ≤ 1/100000)
    (hm : (8:ℝ)^K*(1+10000*h) ≤ N) (ht : 1 ≤ h^4 * Y)
    (hf : Fit Y N H) (hl : 100 ≤ log Y) (hL : (K:ℝ) ≤ log Y)
    (ha : 24*(log Y)^2 ≤ h^2*(log Y)^H)
    (hp : ∀ U : ℝ, 100 ≤ U → (Y:ℝ) ≤ U^4 → (1+h)*U ≤ Y → h/2 ≤ freq Y h U Set.univ)
    (k : ℕ) (hb : (k:ℝ)*128*(log Y)^3 ≤ sg N*h^2*Y) (hg : k ≤ (gold N).card) :
    ∃ D : ℕ, 2*D < N/2 ∧ 2^(K-1)*(N/2) ≤ D^2 ∧ D^2 < 2^K*(N/2) ∧
    ∃ S T : Finset ℕ, S ⊆ fine N ∧ T ⊆ fine N ∧ Disjoint S T ∧
      (∀ d ∈ Finset.Icc 1 D, (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card) ∧
      S.card = (K+1)*k ∧ T.card = (K+1)*k ∧ (S.filter Nat.Prime).card = k ∧ (T.filter Nat.Prime).card = 0 := by
  obtain ⟨V,d,D,hv,hd,hdl,hdr,hp1,hp2,hp3,hp4,hD,hD',h2⟩ := scale hk hy hn hu he hh hs hm hY ht
  obtain ⟨P,g⟩ := geom hk hy hn hu he hh hs hv hd hdl hdr hp1 hp2 hp3 hp4 hD hD' h2
  obtain ⟨hs1,hs2,hs3,_⟩ := g.sizes 0 (by omega)
  obtain ⟨R,hr,hdiff⟩ := layers (2*K) (net Y N h P) k
    (funds g hf hl hL ha (hp _ hs1 hs2 hs3) k hb)
  exact ⟨D,h2,hD,hD',exchange g k hg R hr hdiff⟩
end Lad
end
end

-- DB11
/- SPDX-License-Identifier: Apache-2.0
Adapted from the verified goldbach-proofs modules
Conjectures.Goldbach.BeaumontCentralImbalanceBudget (the threshold and masked coefficient)
and Conjectures.Goldbach.EstermannAlmostAllPolylog (the variable logarithmic exponent).
The former adapts BeaumontCentralGapDensity revision 29a85e9c23a2243976bc2f26ccf767b97705f00a.
We keep half the major-arc lower bound after subtracting the small central mass. -/

namespace Ladder
open Finset Filter MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
open BulkCircle hiding holes masked_count fixed_block window_geometry band_bound boundC
noncomputable section

def holes (x : ℕ) := (target x).filter (fun n => rep x n < (x:ℝ)/36864)

/- The Fourier coefficient, arc measurability and indicator-splitting lemmas are adapted
from TranswarpDrive, goldbach-proofs PR #158 (Apache-2.0), commit
d03fe72a521e7e8e5e06447bc0bae3a1d34465d8. The unrestricted frequency below detects an exceptional integer. -/

private noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma E_add (u v : ℝ) : E (u + v) = E u * E v := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, E ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [E]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : E ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold E c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

theorem full_from_pairs (w : ℕ → ℝ) (n Y : ℕ) :
    (∫ t in (0 : ℝ)..1, (∑ k ∈ Finset.range (Y+1), (w k : ℂ)*E ((k : ℝ)*t))^2 * E (-(n:ℝ)*t)) = ∑ k ∈ Finset.range (Y+1), (if k ≤ n ∧ n-k ≤ Y then ((w k * w (n-k) : ℝ) : ℂ) else 0) := by
  let I := Finset.range (Y+1)
  let term := fun (k j : ℕ) (t : ℝ) =>
    ((w k : ℂ) * (w j : ℂ)) * E (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by dsimp [term, E]; fun_prop
  have hpoint (t : ℝ) : (∑ k ∈ I, (w k : ℂ) * E ((k : ℝ) * t)) ^ 2 * E (-(n : ℝ) * t) =
      ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      E_add, E_add]
    ring
  change (∫ t in (0:ℝ)..1, (∑ k ∈ I, (w k : ℂ) * E ((k : ℝ) * t))^2 * E (-(n:ℝ)*t)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
  simp only [term, intervalIntegral.integral_const_mul, fourier_mode]
  by_cases hk : k ≤ n ∧ n-k ≤ Y
  · rw [ite_eq_left hk, Finset.sum_eq_single (n-k)]
    · simp [show (k:ℤ)+(n-k:ℕ)-n=0 by omega]
    · intro j _ hj
      simp [show (k:ℤ)+j-n≠0 by omega]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [show (k:ℤ)+j-n≠0 by omega]

theorem full_bound {L D x n : ℕ} (hux : L+D+1≤x)
    (win : ∀ k : ℕ, L<k → k≤L+D+1 → k∈band x) :
    (∫ t in (0:ℝ)..1, integrand L D n t).re ≤ rep x n := by
  unfold integrand
  simp_rw [as_mask _ _ _ hux]
  have eq := full_from_pairs (ww L D) n x
  calc
    _ = _ := congrArg Complex.re eq
    _ ≤ _ := ?_
  rw [Complex.re_sum]
  unfold rep
  let P := (band x).filter (fun p => n-p ∈ band x ∧ p≤n)
  have hsub : P ⊆ range (x+1) := fun k hk => (mem_filter.mp (mem_filter.mp hk).1).1
  rw [← Finset.sum_filter_add_sum_filter_not (range (x+1)) (fun k => k ∈ P)]
  have heq : (range (x+1)).filter (fun k => k∈P) = P := by ext k; simp; exact fun hk => Nat.le_of_lt_succ (mem_range.mp (hsub hk))
  rw [heq]
  have hz : ∀ k ∈ (range (x+1)).filter (fun k => k ∉ P),
      (if k≤n ∧ n-k≤x then ((ww L D k*ww L D (n-k):ℝ):ℂ) else 0).re = 0 := by
    intro k hk
    obtain ⟨_,hout⟩ := mem_filter.mp hk
    by_cases h : k≤n ∧ n-k≤x
    · rw [ite_eq_left h]
      by_cases hk' : L<k ∧ k≤L+D+1
      · have hj' : ¬(L<n-k ∧ n-k≤L+D+1) :=
          fun hj => hout (mem_filter.mpr ⟨win k hk'.1 hk'.2,win _ hj.1 hj.2,h.1⟩)
        rw [show ww L D (n-k) = 0 from ite_eq_right hj',mul_zero]; rfl
      · rw [show ww L D k = 0 from ite_eq_right hk',zero_mul]; rfl
    · rw [ite_eq_right h]; rfl
  rw [Finset.sum_eq_zero hz,add_zero]
  apply sum_le_sum
  intro k hk
  obtain ⟨_,hj,hk'⟩ := mem_filter.mp hk
  have hj' := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  rw [ite_eq_left ⟨hk',hj'⟩,Complex.ofReal_re]
  unfold ww
  split_ifs <;> simp_all [mul_nonneg (pw_nonneg _) (pw_nonneg _)]

theorem masked_count {x L D M H : ℕ} {T : ℝ} {A : Set ℝ}
    (hux : L+D+1≤x) (hxD : x≤64*D) (win : ∀ k : ℕ, L<k → k≤L+D+1 → k∈band x)
    (hA : MeasurableSet A) (hT : 0≤T)
    (hmajor : ∀ n∈(Ico (M-H) M) ∩ holes x, (D:ℝ)/288 ≤ (∫ t in (0:ℝ)..1, A.indicator (integrand L D n) t).re)
    (hminor : ∀ t∈Set.Icc (0:ℝ) 1, t∉A → ‖S L D t‖ ≤ T) :
    (((Ico (M-H) M) ∩ holes x).card:ℝ)*((D:ℝ)/576)^2 ≤ T^2 * (((x:ℝ)+1)*(Real.log x)^2) := by
  let Tset := (Ico (M-H) M) ∩ holes x
  let minor (n : ℕ) := ∫ t in (0:ℝ)..1, Aᶜ.indicator (integrand L D n) t
  have hsub : Tset ⊆ range M := fun n hn => mem_range.mpr (mem_Ico.mp (mem_inter.mp hn).1).2
  have hf (n : ℕ) (hn : n∈Tset) : ((D:ℝ)/576)^2 ≤ ‖minor n‖^2 := by
    have hn0 : rep x n < (x:ℝ)/36864 := (mem_filter.mp (mem_inter.mp hn).2).2
    have hfull := full_bound (n:=n) hux win
    have hcont : Continuous (integrand L D n) := by unfold integrand S primeSum phase; fun_prop
    have hRe := congrArg Complex.re (WindowBessel.ExceptionalCoefficients.indicator_integral_split hA (hcont.intervalIntegrable 0 1))
    rw [Complex.add_re] at hRe
    change _ + (minor n).re = _ at hRe
    have hx' : (x:ℝ) ≤ 64*(D:ℝ) := by exact_mod_cast hxD
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hmajor n hn, hRe, (abs_le.mp (Complex.abs_re_le_norm (minor n))).1,hfull,hn0,hx']
  have hmoment : (∑ n ∈ range M, ‖minor n‖^2) ≤ T^2 * ∑ k ∈ range (x+1), (ww L D k)^2 := by
    unfold minor integrand
    simp_rw [as_mask _ _ _ hux] at hminor ⊢
    exact WindowBessel.minorFourthMoment x M (ww L D) A T hA hT hminor
  calc
    _ = ∑ _n ∈ Tset, ((D:ℝ)/576)^2 := by simp [Tset]
    _ ≤ ∑ n ∈ Tset, ‖minor n‖^2 := sum_le_sum hf
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (hmoment.trans (mul_le_mul_of_nonneg_left (mask_energy x L D) (sq_nonneg _)))

theorem window_geometry {e x M : ℕ} (hx : 100≤x) (hsmall : 100*block e x≤x)
    (hJ : ((Ico (M-block e x) M) ∩ holes x).Nonempty) :
    0<start x M ∧ start x M+length x+1≤x ∧ x≤4*start x M ∧
    (∀ k : ℕ, start x M<k → k ≤ start x M+length x+1 → k∈band x) ∧
    ∀ n∈(Ico (M-block e x) M) ∩ holes x, ∃ m : ℕ, n=m+2*(start x M+1) ∧
      m≤length x ∧ length x-m≤block e x+1 := by
  obtain ⟨v,hv⟩ := hJ
  obtain ⟨hi,hh⟩ := mem_inter.mp hv
  have hvI := mem_Ico.mp hi
  have hvT := mem_filter.mp (mem_filter.mp hh).1
  dsimp [start,length] at *
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro k h1 h2
    simp only [band,mem_filter,mem_range]; omega
  · intro n hn
    have hIn := mem_Ico.mp (mem_inter.mp hn).1
    refine ⟨n-2*((M-x/32+1)/2-1+1),?_,?_,?_⟩ <;> omega

private theorem count_algebra (e : ℕ) (x d l c y : ℝ) (hx : 1≤x) (hl : 0<l)
    (hy : 0≤y) (hd : x≤64*d)
    (h : y*(d/576)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2)) :
    y ≤ (2*36864^2*c^2)*x/l^(2*e+18) := by
  have hx0 : 0<x := by linarith
  have hd' : 0≤d := by linarith
  have hp : y*(x/36864)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : x/36864 ≤ d/576) 2) hy).trans h
  rw [le_div_iff₀ (by positivity)]
  have hmax := mul_le_mul_of_nonneg_right (by linarith : x+1≤2*x) (by positivity : 0 ≤ (36864:ℝ)^2*c^2)
  have hL : (l^(e+10))^2 = l^(2*e+18)*l^2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  field_simp at hp
  rw [hL] at hp
  have hpos : (0:ℝ) < l^2 := by positivity
  have h6 : y*l^(2*e+18) ≤ 36864^2*c^2*(x+1) := by
    have h5 : y*l^(2*e+18)*l^2 ≤ 36864^2*c^2*(x+1)*l^2 := by
      calc y*l^(2*e+18)*l^2 = y*(l^(2*e+18)*l^2) := by ring
        _ ≤ 36864^2*c^2*(x+1)*l^2 := hp
    exact le_of_mul_le_mul_right h5 hpos
  linarith only [h6, hmax]

def boundC (e : ℕ) : ℝ := 2*36864^2*((2:ℝ)^(e+11))^2

theorem fixed_block (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ,
      ((((Ico (M-block e x) M) ∩ holes x).card:ℝ)) ≤ boundC e*x/(Real.log x)^(2*e+18) := by
  filter_upwards [eventually_grid e, eventually_major (2*e+36) (by omega), minor_window e,
    eventually_ge_atTop (100:ℕ)] with x hgrid hmaj hmin hx100
  intro M
  let T := (Ico (M-block e x) M) ∩ holes x
  by_cases hT : T.Nonempty
  · obtain ⟨hH,hHx,hsmall,hnum,hxD,hsep,hshort⟩ := grid_bounds e x hgrid
    let L := start x M
    let D := length x
    let Q := cut e x
    obtain ⟨hl,hux,hxL,win,freq⟩ := window_geometry hx100 hsmall hT
    have hD : 0<D := by omega
    have hDL : D≤L := by dsimp [D,length,L] at *; omega
    have hxR : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    let A := GoldbachBlockGeometry.arcs Q D
    have hmajor (n : ℕ) (hn : n∈T) :
        (D:ℝ)/288 ≤ (∫ t in (0:ℝ)..1, A.indicator (integrand L D n) t).re := by
      obtain ⟨m,heq,hmd,hdm⟩ := freq n hn
      have he := (mem_filter.mp (mem_filter.mp (mem_inter.mp hn).2).1).2.1
      have hmd' : (D:ℝ) ≤ (block e x:ℝ)+1+m := by
        exact_mod_cast (show D ≤ block e x+1+m by omega)
      apply hmaj L D n m hxD hl hux heq he hmd hsep
      exact (mul_le_mul_of_nonneg_left (by linarith only [hmd'] : (D:ℝ)-m≤block e x+1) (by positivity)).trans hshort
    have hm := masked_count (A:=A) hux hxD win (GoldbachEstermann.measurable_block_arcs _ _)
      (by positivity : 0≤(2:ℝ)^(e+11)*x/(Real.log x)^(e+10)) hmajor (hmin L D hxL hD hDL hux)
    exact count_algebra e x D _ _ _ hxR hlog (Nat.cast_nonneg _) (by exact_mod_cast hxD) hm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card:ℝ) ≤ _
    rw [he]; simp only [card_empty,Nat.cast_zero]
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    refine div_nonneg (mul_nonneg (by unfold boundC; positivity) (Nat.cast_nonneg _)) ?_
    exact pow_nonneg hlog.le _

theorem band_bound (e : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ((holes x).card : ℝ) * (Real.log x)^e ≤ C * x := by
  refine ⟨3000000*4^(e+18)*boundC e, by unfold boundC; positivity, ?_⟩
  filter_upwards [fixed_block e, eventually_grid e, eventually_ge_atTop (100:ℕ)] with x hm hg hx100
  obtain ⟨hH,hHx,_,hnum,_,_,_⟩ := grid_bounds e x hg
  have hI : (Ico x (2*x)).filter (fun n => n∈holes x) = holes x := by
    ext n
    constructor
    · intro hn; exact (mem_filter.mp hn).2
    · intro hn; have hg := (mem_filter.mp (mem_filter.mp hn).1).2
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hn⟩
  have short (M : ℕ) : (Ico (M-block e x) M).filter (fun n => n∈holes x) = (Ico (M-block e x) M) ∩ holes x := by
    ext n; simp
  have bound := GoldbachEstermann.dyadic_short_block_count (fun n => n∈holes x) hH hHx
    (boundC e*x/(Real.log x)^(2*e+18)) (fun M _ _ => by rw [short]; exact hm M)
  rw [hI] at bound
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hfactor : ((x/block e x+1:ℕ):ℝ) ≤ (3000000*4^(e+18))*(Real.log x)^(e+18) := by
    have hnum' : ((x/block e x+1:ℕ):ℝ) ≤ 3000000*(root e x:ℝ) := by exact_mod_cast hnum
    have hc := Polylog.cutoff_le_log (e+18) (by omega : 2≤x)
    rw [mul_pow] at hc
    dsimp [root] at hnum'
    linarith only [hc, hnum']
  have hsplit : (Real.log x)^(2*e+18) = (Real.log x)^e * (Real.log x)^(e+18) := by
    rw [← pow_add]; congr 1; ring
  have key : ((holes x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+18) ≤
      (3000000*4^(e+18)*boundC e) * x * (Real.log x)^(e+18) := by
    calc ((holes x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+18)
        = ((holes x).card:ℝ) * (Real.log x)^(2*e+18) := by rw [hsplit]; ring
      _ ≤ (((x/block e x+1:ℕ):ℝ) * (boundC e*x/(Real.log x)^(2*e+18))) * (Real.log x)^(2*e+18) :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hlog.le _)
      _ = ((x/block e x+1:ℕ):ℝ) * (boundC e*x) := by
          have hne : (Real.log x)^(2*e+18) ≠ 0 := pow_ne_zero _ (ne_of_gt hlog)
          field_simp
      _ ≤ ((3000000*4^(e+18))*(Real.log x)^(e+18)) * (boundC e * x) := by
          exact mul_le_mul_of_nonneg_right hfactor (by unfold boundC; positivity)
      _ = (3000000*4^(e+18)*boundC e) * x * (Real.log x)^(e+18) := by ring
  have hpos : (0:ℝ) < (Real.log x)^(e+18) := pow_pos hlog _
  exact le_of_mul_le_mul_right key hpos

end
end Ladder

namespace Ladder
open Filter

theorem exceptional (B : ℕ) : ∀ᶠ Y : ℕ in Filter.atTop,
    ((holes (7*Y/8)).card:ℝ) ≤ (Y:ℝ)/(Real.log Y)^(B+1) := by
  obtain ⟨C,hC,h⟩ := band_bound (B+2)
  have ht : Tendsto (fun Y : ℕ => 7*Y/8) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (2*a)] with Y hy using by omega
  have hl : Tendsto (fun Y : ℕ => Real.log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h, eventually_ge_atTop 8,
    hl.eventually (eventually_ge_atTop ((2:ℝ)^(B+2)*C))] with Y hb hy hL
  let x := 7*Y/8
  change ((holes x).card:ℝ) * (Real.log x)^(B+2) ≤ C * x at hb
  change ((holes x).card:ℝ) ≤ _
  have hx2 : 2 ≤ (x:ℝ) := by exact_mod_cast (show 2 ≤ x by unfold x; omega)
  have hxy : (x:ℝ) ≤ Y := by exact_mod_cast (show x ≤ Y by unfold x; omega)
  have hyx : (Y:ℝ) ≤ 2*x := by exact_mod_cast (show Y ≤ 2*x by unfold x; omega)
  have hly : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log Y ≤ 2*Real.log x := by
    have h' := Real.log_le_log (show 0 < (Y:ℝ) by linarith) (show (Y:ℝ) ≤ (x:ℝ)^2 by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h'
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hly
  calc
    _ = ((holes x).card:ℝ) * (Real.log Y)^(B+2) := by rw [mul_assoc, ← pow_succ]
    _ ≤ ((holes x).card:ℝ) * (2*Real.log x)^(B+2) := by gcongr
    _ = 2^(B+2) * (((holes x).card:ℝ) * (Real.log x)^(B+2)) := by
      rw [mul_pow, mul_left_comm]
    _ ≤ 2^(B+2) * (C * x) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (x:ℝ) * (2^(B+2) * C) := by ring
    _ ≤ Y * Real.log Y := mul_le_mul hxy hL (by positivity) (by positivity)

end Ladder

/-!
The restriction to prime pairs and logarithmic weight estimate follow
BulkCircle.rep_le in Conjectures.Goldbach.BeaumontCentralImbalanceBudget
(Apache-2.0). We fold the two orientations into Lad.gold, reserving one
term for the midpoint. The prime-to-gold argument also follows Lad.center
in Conjectures.TriangleLogSaving.Da09.Center.
-/

namespace Ladder

open Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.BulkCircle
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc

private theorem db_gold_mem {Y N p : ℕ} (hy : 1024 ≤ N) (hu : 20*N ≤ 21*Y)
    (hp : p ∈ band (7*Y/8)) (hsmall : 2*p < N) (hpr : p.Prime) (hq : (N-p).Prime) :
    p ∈ Lad.gold N := by
  have hh := (mem_filter.mp hp).2.1
  have hp5 : 5 ≤ p := by omega
  have hp4 : N ≤ 4*p := by omega
  simp only [Lad.gold, Lad.fine, mem_filter, mem_Icc, hpr.minFac_eq]
  refine ⟨⟨⟨⟨⟨by omega,by omega⟩,hp4,hsmall⟩,hq,?_⟩,?_⟩,hpr⟩
  · have hsq : p^2 ≤ p^3 := pow_le_pow_right₀ hpr.one_le (by decide : 2 ≤ 3)
    nlinarith
  · rintro ⟨r,hr⟩
    exact (Nat.prime_iff.mp hpr).not_isSquare ⟨r, by rw [← sq,hr]⟩

private theorem db_rep_up {Y N : ℕ} (hy : 1024 ≤ N)
    (hu : 20*N ≤ 21*Y) (he : Even N) :
    rep (7*Y/8) N ≤ (2*((Lad.gold N).card:ℝ)+1) * (Real.log Y)^2 := by
  let x := 7*Y/8
  let P := (band x).filter (fun p => N-p ∈ band x ∧ p ≤ N)
  let B := P.filter (fun p => p.Prime ∧ (N-p).Prime)
  have heq : rep x N = ∑ p ∈ B, primeWeight p * primeWeight (N-p) := by
    unfold B
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> by_cases hq : (N-p).Prime <;>
      simp [primeWeight,hp,hq]
  obtain ⟨j,hj⟩ := he
  let G := Lad.gold N
  have hsub : B ⊆ (G ∪ G.image (fun q => N-q)) ∪ {j} := by
    intro p hp
    obtain ⟨hpP,hpr,hqr⟩ := mem_filter.mp hp
    obtain ⟨hpB,hqB,hpn⟩ := mem_filter.mp hpP
    rcases lt_trichotomy p j with h | h | h
    · exact mem_union_left _ (mem_union_left _
        (db_gold_mem hy hu hpB (by omega) hpr hqr))
    · exact mem_union_right _ (mem_singleton.mpr h)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨N-p,db_gold_mem hy hu hqB (by omega) hqr (by rwa [Nat.sub_sub_self hpn]),
          Nat.sub_sub_self hpn⟩))
  have hc : (B.card:ℝ) ≤ 2*(G.card:ℝ)+1 := by
    have h₁ := (card_le_card hsub).trans (card_union_le _ _)
    have h₂ := card_union_le G (G.image (fun q => N-q))
    have h₃ : (G.image (fun q => N-q)).card ≤ G.card := card_image_le
    rw [card_singleton] at h₁
    exact_mod_cast (show B.card ≤ 2*G.card+1 by omega)
  have bound (k : ℕ) (h : k ∈ band x) (hk : k.Prime) : primeWeight k ≤ Real.log Y := by
    rw [primeWeight, ite_eq_left hk]
    apply Real.log_le_log (by exact_mod_cast hk.pos)
    have hm := mem_range.mp (mem_filter.mp h).1
    unfold x at hm
    exact_mod_cast (show k ≤ Y by omega)
  calc
    _ = _ := heq
    _ ≤ ∑ _p ∈ B, (Real.log Y)^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpP,hpr,hqr⟩ := mem_filter.mp hp
      obtain ⟨hpB,hqB,_⟩ := mem_filter.mp hpP
      rw [sq]
      exact mul_le_mul (bound p hpB hpr) (bound _ hqB hqr)
        (pw_nonneg _) (Real.log_natCast_nonneg _)
    _ = (B.card:ℝ) * (Real.log Y)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem many_gold {Y N : ℕ} (hy : 1024 ≤ Y) (hl : 100000 ≤ Real.log Y)
    (hn : Y ≤ N) (hu : 20*N ≤ 21*Y) (he : Even N) (hs : (Real.log Y)^4 ≤ Y)
    (hr : ((7*Y/8:ℕ):ℝ)/36864 ≤ rep (7*Y/8) N) :
    (Y:ℝ)/(1000000*(Real.log Y)^2) ≤ ((Lad.gold N).card:ℝ) := by
  have h := hr.trans (db_rep_up (hy.trans hn) hu he)
  have hx : (Y:ℝ) ≤ 2 * ((7*Y/8:ℕ):ℝ) := by
    exact_mod_cast (show Y ≤ 2*(7*Y/8) by omega)
  have hh : 1000000 * (Real.log Y)^2 ≤ (Y:ℝ) := by
    have hL : 1000000 ≤ (Real.log Y)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hL (sq_nonneg _)).trans
      (by rw [← pow_add]; exact hs)
  have hL : 0 < Real.log Y := by linarith
  have hY : 0 ≤ (Y:ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  linarith only [hx, h, hh, hY]

end Ladder

namespace Ladder
open Finset

noncomputable def sigma (N : ℕ) :=
  ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)

private lemma sigma_prod (S : Finset ℕ) (hs : ∀ p ∈ S, 3 ≤ p) :
    1 ≤ (∏ p ∈ S, ((p:ℝ)-1)/((p:ℝ)-2)) ∧
      (∏ p ∈ S, ((p:ℝ)-1)/((p:ℝ)-2)) ≤ (S.card:ℝ) + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hmax ih =>
    have hp : 3 ≤ p := hs p (mem_insert_self _ _)
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
    have hpos : 0 < (p:ℝ)-2 := by linarith only [hp']
    have hs' : ∀ q ∈ S, 3 ≤ q := fun q hq => hs q (mem_insert_of_mem hq)
    have hpn : p ∉ S := fun h => (lt_irrefl p) (hmax p h)
    have hsub : S ⊆ Ico 3 p := fun q hq => mem_Ico.mpr ⟨hs' q hq, hmax q hq⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hpc : (S.card:ℝ)+3 ≤ p := by exact_mod_cast (show S.card+3 ≤ p by omega)
    have hm : 1 ≤ ((p:ℝ)-1)/((p:ℝ)-2) := (one_le_div hpos).mpr (by linarith)
    obtain ⟨hl,hu⟩ := ih hs'
    rw [prod_insert hpn, card_insert_of_notMem hpn, Nat.cast_add, Nat.cast_one]
    refine ⟨one_le_mul_of_one_le_of_one_le hm hl, ?_⟩
    refine (mul_le_mul_of_nonneg_left hu ((by norm_num : (0:ℝ) ≤ 1).trans hm)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith only [hpc]

theorem sigma_bound {N Y : ℕ} (hy : 1024 ≤ Y) (hl : 100 ≤ Real.log Y) (hn : Y ≤ N)
    (hu : N ≤ 2*Y) : 1 ≤ sigma N ∧ sigma N ≤ 10 * Real.log Y := by
  let S := (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N)
  have hs : ∀ p ∈ S, 3 ≤ p := fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1
  obtain ⟨hprod,hcard⟩ := sigma_prod S hs
  refine ⟨hprod,hcard.trans ?_⟩
  have hN : 0 < N := by omega
  have hsub : S ⊆ N.primeFactors := by
    intro p hp
    exact (Nat.mem_primeFactors_of_ne_zero hN.ne').mpr (mem_filter.mp hp).2
  have hdvd : (∏ p ∈ S, p) ∣ N :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) N.prod_primeFactors_dvd
  have hpow : 2 ^ S.card ≤ 2*Y := by
    calc
      2 ^ S.card = ∏ _ ∈ S, (2:ℕ) := by rw [prod_const]
      _ ≤ ∏ p ∈ S, p := prod_le_prod fun p hp => le_trans (show 2 ≤ 3 by decide) (hs p hp)
      _ ≤ N := Nat.le_of_dvd hN hdvd
      _ ≤ 2*Y := hu
  have hpow' : (2:ℝ)^S.card ≤ 2*Y := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpow'
  have hY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  rw [Real.log_pow, Real.log_mul (by norm_num) hY.ne'] at hlog
  have hlo : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hhi : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  linarith only [hl, hlog, hhi, mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg S.card)]

end Ladder

/- Adapted from the verified Goldbach-Proof community modules
   Conjectures.TriangleLogSaving.Da09.Prime and Da09.Pick (Apache 2.0).
   The progression estimate is passed explicitly with the statement of
   Gv03.Progress (CellP.progress, using GRH by Levent Alpöge with Claude).
   Here the exponent 12 is replaced by A+2 for shrinking band width. -/
namespace Ladder
open Finset Filter Real Lad
open scoped Classical

def Progress : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (n q a l u : ℕ), 1024 ≤ n → 0 < q → q ≤ n →
    a.Coprime q → l ≤ u → u ≤ n →
    |(∑ z ∈ (Ico l u).filter (fun z => z % q = a % q), CellP.tw z) -
        ((u-l : ℕ) : ℝ) / (Nat.totient q : ℝ)| ≤ C * CellP.tau n ^ 4 * Real.sqrt n

private theorem roomP (A : ℕ) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ U : ℝ in atTop, 1024 ≤ U ∧ 1 ≤ log U ∧
      (8*C+1) * 4^(A+2) * (log U)^(A+4) ≤ √U := by
  let D := (8*C+1) * 4^(A+2)
  have hd : 0 < D := by unfold D; positivity
  have he := (isLittleO_pow_exp_pos_mul_atTop (A+4) (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < D⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop 1024, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually he] with U hu hl h
  refine ⟨hu, hl, ?_⟩
  have hp : 0 < U := by linarith
  have h0 : 0 ≤ log U := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 (A+4)), abs_of_pos (exp_pos _)] at h
  rw [show 1/2 * log U = log U / 2 by ring, Real.exp_half, Real.exp_log hp] at h
  exact (le_inv_mul_iff₀ hd).mp h

private theorem prime (pg : Progress) (A : ℕ) : ∀ᶠ Z : ℕ in atTop, ∀ U u : ℝ, 100 ≤ U → (Z:ℝ) ≤ U^4 → U ≤ u → u ≤ 2*U → u ≤ Z →
    |(∑ p ∈ Lad.box Z U u, log p) - (u-U)| ≤ U/(log Z)^(A+2) := by
  obtain ⟨C, hc, H⟩ := pg
  obtain ⟨M, hm⟩ := eventually_atTop.1 (roomP A C hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M^4))]
    with Z hz U u hU hZ hu hu' huz
  have hp : 0 < U := by linarith
  obtain ⟨hl, hL, hr⟩ := hm U (by
    by_contra! hh
    exact (pow_lt_pow_left₀ hh hp.le (by decide : 4 ≠ 0)).not_ge (hz.trans hZ))
  let n := ⌈2*U⌉₊
  have hn : 2*U ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 4*U := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*U by positivity)
    unfold n
    linarith
  have hnn : 1024 ≤ n := by exact_mod_cast (show (1024:ℝ) ≤ n by linarith)
  have hle := Nat.ceil_le_ceil hu
  have h := H n 1 0 ⌈U⌉₊ ⌈u⌉₊ hnn (by decide) (by omega) (by simp) hle (Nat.ceil_le_ceil hu')
  have eq : Lad.box Z U u = (Ico ⌈U⌉₊ ⌈u⌉₊).filter Nat.Prime := by
    ext p
    simp only [Lad.box, mem_filter, mem_Icc, mem_Ico, Nat.ceil_le, Nat.lt_ceil]
    constructor
    · exact fun a => ⟨a.2.2, a.2.1⟩
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨⟨c.two_le, by exact_mod_cast (b.le.trans huz)⟩,c,a,b⟩
  simp only [Nat.mod_one, Finset.filter_true, Nat.totient_one, Nat.cast_one, div_one,
    Nat.cast_sub hle, CellP.tw, CellP.tau, show 4 = 2*2 from rfl, pow_mul,
    Real.sq_sqrt (Real.log_nonneg (show (1:ℝ) ≤ n by linarith))] at h
  rw [eq, sum_filter]
  have hlN : log n ≤ 2 * log U := by
    have := log_le_log (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ U^2 by nlinarith)
    simpa [Real.log_pow] using this
  have hs : √(n:ℝ) ≤ 2*√U := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hp.le]⟩
  have hlog : 0 < log Z := log_pos (by linarith)
  have hz' : log Z ≤ 4 * log U := by
    simpa [Real.log_pow] using log_le_log (show 0 < (Z:ℝ) by linarith) hZ
  have hbig : 1 ≤ (log U)^2 * √U :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_sqrt.mpr (by linarith))
  have hb : C * log n ^ 2 * √(n:ℝ) ≤ C * (2*log U)^2 * (2*√U) := by
    have := log_nonneg (show (1:ℝ) ≤ n by linarith)
    gcongr
  apply (le_div_iff₀ (by positivity : 0 < log Z ^ (A+2))).mpr
  calc
    _ ≤ ((8*C+1) * (log U)^2 * √U) * (4*log U)^(A+2) := by
      gcongr
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2, Nat.le_ceil u, Nat.le_ceil U,
        Nat.ceil_lt_add_one hp.le, Nat.ceil_lt_add_one (hp.le.trans hu)]
    _ = ((8*C+1) * 4^(A+2) * (log U)^(A+4)) * √U := by
      rw [mul_pow, show A+4 = 2+(A+2) by omega, pow_add]
      ring
    _ ≤ √U * √U := by gcongr
    _ = U := Real.mul_self_sqrt hp.le

theorem freq (pg : Progress) (A : ℕ) :
    ∀ᶠ Y : ℕ in Filter.atTop, let h := 1/(100000*(Real.log Y)^A)
    ∀ U : ℝ, 100 ≤ U → (Y:ℝ) ≤ U^4 → (1+h)*U ≤ Y → h/2 ≤ Lad.freq Y h U Set.univ := by
  have hlog : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [prime pg A, hlog.eventually (eventually_ge_atTop 1000)]
    with Y hprime hl
  intro h
  have hpos : 0 < log Y := by linarith
  have hh : 0 < h := by unfold h; positivity
  have ht : h ≤ 1 := by
    unfold h
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [one_le_pow₀ (show 1 ≤ log Y by linarith) (n := A)]
  have hm : 2 ≤ h * (log Y)^(A+2) := by
    unfold h
    rw [pow_add]
    field_simp
    nlinarith only [hl]
  intro U hu h4 huY
  have hU : 0 < U := by linarith
  have hsum := (abs_le.mp (hprime U _ hu h4 (by nlinarith) (by nlinarith) huY)).1
  have he : U/(log Y)^(A+2) ≤ h/2*U := by
    apply (div_le_iff₀ (pow_pos hpos _)).mpr
    linarith only [mul_le_mul_of_nonneg_right hm hU.le]
  simp only [Lad.freq, Lad.band, Set.mem_univ, filter_true]
  apply (le_div_iff₀ hU).mpr
  linarith only [he, hsum]

end Ladder

namespace Ladder

theorem win {K A B N Y : ℕ} (hA : 1 ≤ A) (hK : 8^K ≤ Y)
    (hL : 1000000 ≤ Real.log Y) (hpow : (Real.log Y)^(4*A+26) ≤ Y)
    (hlo : (Y:ℝ)*(1+1/(2*(Real.log Y)^A)) ≤ (N:ℝ))
    (hhi : (N:ℝ) ≤ Y*(1+1/(Real.log Y)^A)) :
    let L := Real.log Y
    let h := 1/(100000*L^A)
    Y ≤ N ∧ 20*N ≤ 21*Y ∧ (K:ℝ) ≤ L ∧ 0 < h ∧ h*K ≤ 1/100000 ∧
    (8:ℝ)^K*(1+10000*h) ≤ N ∧ 1 ≤ h^4 * Y ∧ 24*L^2 ≤ h^2*L^(2*A+7+B) := by
  intro L h
  change 1000000 ≤ L at hL
  change L^(4*A+26) ≤ (Y:ℝ) at hpow
  change (Y:ℝ)*(1+1/(2*L^A)) ≤ N at hlo
  change (N:ℝ) ≤ Y*(1+1/L^A) at hhi
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLA : L ≤ L^A := le_self_pow₀ hL1 (by omega)
  have hP : 0 < L^A := by positivity
  have hK' : (8:ℝ)^K ≤ Y := by exact_mod_cast hK
  have hkl : (K:ℝ) ≤ L := by
    have hlog := Real.log_le_log (by positivity) hK'
    rw [Real.log_pow] at hlog
    have h8 : 1 ≤ Real.log 8 := by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
      norm_num
      linarith only [Real.log_two_gt_d9]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h8).trans hlog
  have hn : (Y:ℝ) ≤ N :=
    (le_mul_of_one_le_right (Nat.cast_nonneg Y) (le_add_of_nonneg_right (by positivity))).trans hlo
  have hfrac : 1/L^A ≤ 1/20 := by
    rw [div_le_div_iff₀ hP (by norm_num)]
    linarith only [hLA,hL]
  have hn' : (20:ℝ)*N ≤ 21*Y := by
    linarith only [hhi, mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg Y)]
  have hh : 0 < h := by unfold h; positivity
  refine ⟨by exact_mod_cast hn, by exact_mod_cast hn', hkl, hh, ?_, ?_, ?_, ?_⟩
  · unfold h
    field_simp
    linarith only [hkl, hLA]
  · refine le_trans ?_ hlo
    apply mul_le_mul hK' _ (by positivity) (Nat.cast_nonneg _)
    apply add_le_add_right
    unfold h
    field_simp
    norm_num
  · have hp : (100000:ℝ)^4 ≤ L^26 := by
      calc
        (100000:ℝ)^4 ≤ L^4 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL]) _
        _ ≤ L^26 := pow_le_pow_right₀ hL1 (by decide)
    have hY : (100000*L^A)^4 ≤ (Y:ℝ) := by
      rw [mul_pow, mul_comm]
      rw [pow_add, Nat.mul_comm 4 A, pow_mul] at hpow
      exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans hpow
    unfold h
    rw [div_pow, one_pow, one_div]
    exact (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using hY)
  · have hp : (24:ℝ)*100000^2 ≤ L^(5+B) := by
      calc
        (24:ℝ)*100000^2 ≤ 1000000^2 := by norm_num
        _ ≤ L^2 := pow_le_pow_left₀ (by norm_num) hL _
        _ ≤ L^(5+B) := pow_le_pow_right₀ hL1 (by omega)
    unfold h
    rw [show 2*A+7+B = A*2+2+(5+B) by omega, pow_add, pow_add, pow_mul]
    field_simp
    linarith only [hp]

end Ladder

namespace Ladder
noncomputable section
open Finset Real Filter
open scoped Classical


theorem scale (A : ℕ) : ∀ᶠ Y : ℕ in atTop, 1000000 ≤ log Y ∧ (log Y)^(4*A+26) ≤ Y := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (isLittleO_log_rpow_rpow_atTop (↑(4*A+26)) (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hl.eventually (eventually_ge_atTop 1000000),
    tendsto_natCast_atTop_atTop.eventually hh] with y hy hi
  change 1000000 ≤ log y at hy
  refine ⟨hy,?_⟩
  simpa only [Real.rpow_natCast, Real.rpow_one, one_mul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (log_natCast_nonneg y) _),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) y)] using hi

theorem amount {A : ℕ} {L s S Y : ℝ} {g : ℕ} (hl : 1000000 ≤ L) (hp : L^(4*A+26) ≤ Y)
    (hs : 1 ≤ s) (hs' : s ≤ 10*L) (hS : s ≤ S) (hg : Y/(1000000*L^2) ≤ g) :
    let h := 1/(100000*L^A)
    ∃ t : ℕ, 0 < t ∧ t ≤ g ∧ (t:ℝ)*128*L^3 ≤ S*h^2*Y ∧
      1/10000000000000*s*Y/L^(2*A+3) ≤ t := by
  intro h
  have hL : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hp
  have hs0 : 0 < s := by linarith
  have hP : 1 ≤ L^A := one_le_pow₀ hL
  have hpower : L^(2*A+3) = (L^A)^2*L^3 := by
    rw [pow_add,mul_comm 2 A,pow_mul]
  let R := 1/10000000000000*s*Y/L^(2*A+3)
  have hR : 1 ≤ R := by
    have h4 : 10000000000000 ≤ L^4 :=
      le_trans (by norm_num : (10000000000000:ℝ) ≤ 1000000^4) (by gcongr)
    have hh : 10000000000000 * L^(2*A+3) ≤ Y := calc
      _ ≤ L^4 * L^(2*A+3) := by gcongr
      _ = L^(4+(2*A+3)) := (pow_add _ _ _).symm
      _ ≤ L^(4*A+26) := pow_le_pow_right₀ hL (by omega)
      _ ≤ Y := hp
    apply (le_div_iff₀ (by positivity : 0 < L^(2*A+3))).mpr
    linarith only [hh,le_mul_of_one_le_left hY.le hs]
  let t := ⌈R⌉₊
  have ht : R ≤ (t:ℝ) := Nat.le_ceil _
  have ht' : (t:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)]
  refine ⟨t, Nat.cast_pos (α:=ℝ) |>.mp (by linarith), Nat.cast_le (α:=ℝ) |>.mp
    (ht'.trans (le_trans ?_ hg)), ?_, ht⟩
  · unfold R
    rw [hpower]
    field_simp
    have hx : 1 ≤ (L^A)^2 := one_le_pow₀ hP
    nlinarith only [hs',hL,le_mul_of_one_le_right hL0.le hx]
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht'
      (by norm_num : (0:ℝ) ≤ 128)) (by positivity)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS
      (sq_nonneg h)) hY.le)
    unfold R h
    rw [hpower]
    field_simp
    norm_num

end
end Ladder

namespace Ladder
open Finset Filter Real
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.BulkCircle hiding holes band_bound
open scoped Classical
noncomputable section

lemma split_budget {L Y : ℝ} (hy : 0 ≤ Y) (hl : 1000000 ≤ L) (A B : ℕ) :
    Y/L^(2*A+7+B) + Y/L^(B+1) ≤ Y/L^B := by
  have hl1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hh : Y/L^(2*A+7+B) ≤ Y/L^(B+1) :=
    div_le_div_of_nonneg_left hy (by positivity) (pow_le_pow_right₀ hl1 (by omega))
  refine (add_le_add_left hh _).trans ?_
  rw [pow_succ]
  field_simp
  nlinarith

def Grid : Prop := (open scoped Classical in
let Sg := fun N : ℕ => 2 * ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
 (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)
∀ H : ℕ, 1 ≤ H → ∃ y₀ : ℕ, ∀ Y : ℕ, y₀ ≤ Y → 1024 ≤ Y →
let L := Real.log Y
let J := (Finset.Ico Y (2*Y)).filter Even
let box := fun u v : ℝ => (Finset.Icc 2 Y).filter fun (p : ℕ) => p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) < v
let good := fun N : ℕ => ∀ U V u v : ℝ, 0 < U → 0 < V → (Y:ℝ) ≤ U^4 → (Y:ℝ) ≤ V^4 →
 U ≤ u → u ≤ 2*U → V ≤ v → v ≤ 2*V → (Y:ℝ)/8 ≤ U*V → u*v ≤ 2*(Y:ℝ)/3 →
 let W := fun p : ℕ => ∑ q ∈ (box V v).filter (fun q => (N-p*q).Prime),
  Real.log q * Real.log (N-p*q : ℕ)
 (∑ p ∈ box U u, |W p - Sg N*(v-V)|) ≤ U*V/L^H
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H)

theorem finish (pg : Progress) (dc : Grid) : (open scoped Classical in
let σ := fun N : ℕ => ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)
∀ A B : ℕ, 1 ≤ A → 1 ≤ B → ∃ c : ℝ, 0 < c ∧
∃ y₀ : ℕ, ∀ Y K : ℕ, y₀ ≤ Y → 1024 ≤ Y → 1 ≤ K → 8^K ≤ Y →
let L := Real.log Y
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) =>
 Even N ∧ Y*(1+1/(2*L^A)) ≤ (N:ℝ) ∧ (N:ℝ) ≤ Y*(1+1/L^A)
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 ∃ D : ℕ, 2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X ∧
 let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
 let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
 ∃ (S T : Finset ℕ) (t : ℕ), S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
  same S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card ∧
 c*σ N*Y/L^(2*A+3) ≤ t
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^B) := by

  intro σ A B hA hB
  let H := 2*A+7+B
  obtain ⟨W,hw⟩ := dc H (by unfold H; omega)
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop W).and ((eventually_ge_atTop (100000000:ℕ)).and
      ((scale A).and ((freq pg A).and (exceptional B)))))
  refine ⟨1/10000000000000, by norm_num, Y₀, ?_⟩
  intro Y K hY hy hk hK L J good
  obtain ⟨hwY,hlarge,⟨hl,hpow⟩,hfreq,hexc⟩ := hY₀ Y hY
  have hbad := hw Y hwY hy
  let E := @Finset.filter ℕ (fun N => ¬ Lad.Fit Y N H) (fun _ => Classical.propDecidable _)
    ((Ico Y (2*Y)).filter Even)
  have hE : (E.card:ℝ) ≤ (Y:ℝ)/L^H := hbad
  let bad := @Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J
  have sub : bad ⊆ E ∪ holes (7*Y/8) := by
    intro N hm
    obtain ⟨hj,hnot⟩ := (@Finset.mem_filter ℕ (fun N => ¬good N)
      (fun _ => Classical.propDecidable _) J N).mp hm
    obtain ⟨hi,he,hlo,hhi⟩ := mem_filter.mp hj
    rw [mem_union]
    by_contra! hne
    have hfit : Lad.Fit Y N H := by
      by_contra hn
      exact hne.1 ((@Finset.mem_filter ℕ (fun N => ¬Lad.Fit Y N H)
        (fun _ => Classical.propDecidable _) ((Ico Y (2*Y)).filter Even) N).mpr
          ⟨mem_filter.mpr ⟨hi,he⟩,hn⟩)
    obtain ⟨hn,hu,hkl,hh,hs,h8,h4,hp⟩ := win (B:=B) hA hK hl hpow hlo hhi
    have hre : ((7*Y/8:ℕ):ℝ)/36864 ≤ rep (7*Y/8) N := by
      by_contra! he'
      exact hne.2 (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (by omega),he,by omega,by omega⟩,he'⟩)
    have hsmall : (log Y)^4 ≤ Y := le_trans
      (pow_le_pow_right₀ (by linarith only [hl] : 1 ≤ log Y) (show 4 ≤ 4*A+26 by omega)) hpow
    have hg := many_gold hy (by linarith) hn hu he hsmall hre
    have hσ := sigma_bound hy (by linarith) hn (by omega)
    have htone : sigma N ≤ Lad.sg N := (Lad.tone N (by omega)).2
    obtain ⟨t,ht,htg,hb,hts⟩ := amount (A:=A) hl hpow hσ.1 hσ.2 htone hg
    obtain ⟨D,hd,h1,h2,S,T,hS,hT,hdj,hsm,hSc,hTc,hgS,hgT⟩ :=
      Lad.run hk hy hlarge hn (by omega) he hh hs h8 h4 hfit (by linarith) hkl hp hfreq t hb htg
    apply hnot
    exact ⟨D,hd,h1,h2,S,T,t,hS,hT,hdj,hsm,ht,hgS,hgT,hSc,hTc.trans hSc.symm,hts⟩
  have hcard : (bad.card:ℝ) ≤ (E.card:ℝ) + ((holes (7*Y/8)).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le E (holes (7*Y/8)))
  exact (hcard.trans (add_le_add hE hexc)).trans (split_budget (Nat.cast_nonneg Y) hl A B)

end
end Ladder

theorem Conjectures.TriangleLogSaving.Db11 : (open scoped Classical in
let σ := fun N : ℕ => ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)
∀ A B : ℕ, 1 ≤ A → 1 ≤ B → ∃ c : ℝ, 0 < c ∧
∃ y₀ : ℕ, ∀ Y K : ℕ, y₀ ≤ Y → 1024 ≤ Y → 1 ≤ K → 8^K ≤ Y →
let L := Real.log Y
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) =>
 Even N ∧ Y*(1+1/(2*L^A)) ≤ (N:ℝ) ∧ (N:ℝ) ≤ Y*(1+1/L^A)
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 ∃ D : ℕ, 2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X ∧
 let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
 let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
 ∃ (S T : Finset ℕ) (t : ℕ), S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
  same S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card ∧
 c*σ N*Y/L^(2*A+3) ≤ t
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^B) := by
  exact Ladder.finish CellP.progress Conjectures.TriangleLogSaving.Dc04
