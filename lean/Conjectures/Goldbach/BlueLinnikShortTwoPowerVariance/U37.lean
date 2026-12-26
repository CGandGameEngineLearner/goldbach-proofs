import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U36
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger037 for the common LinnikFiveUnconditional environment.

/- RillShelf -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

lemma Reservoir.less (h : Reservoir M 6 D) (hm : m ≤ M) : Reservoir m 6 D := by
  refine ⟨h.one,fun i hi => h.div _ (Icc_subset_Icc_right ?_ hi)⟩
  gcongr

theorem Reservoir.shallow (h : Reservoir M 6 D) (hm : m ≤ M) :
    (∑ q ∈ Icc 1 (M^6), mass m q 6) ≤ 2 * (M:ℝ)^11 * m * D^12 := by
  have hc := h.less hm
  have hp := h.one
  refine (average (lanes 6) Prod.snd hc.div hc.one (M^6)).trans ?_
  rw [Nat.cast_pow]
  have h1 : (M:ℝ)^6*((m:ℝ)^6 * D^(2*6)) ≤ (M:ℝ)^11*m*D^12 := by
    rw [show (m:ℝ)^6 = m^5 * (m:ℝ) from pow_succ _ 5]
    calc
      _ ≤ (M:ℝ)^6*(M^5*(m:ℝ)*D^(2*6)) := by gcongr
      _ = _ := by ring
  have h2 : (m:ℝ)^(2*6)*D ≤ (M:ℝ)^11*m*D^12 := by
    rw [show (m:ℝ)^(2*6) = m^11 * (m:ℝ) from pow_succ _ 11]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) (Nat.cast_le.mpr hm) _) (by positivity)) (le_self_pow₀ hp
      (by decide : 12 ≠ 0)) (by positivity) (by positivity)
  linarith

theorem Reservoir.light (h : Reservoir M 6 D) (hm : m ≤ M) :
    (∑ q ∈ Icc 1 (M^6), fee m 6 q)^12 ≤
      2 * D^12 * (M:ℝ)^83 * m^12 := by
  refine (holder _ _ (fun _ _ => fee_nn _ _ _) (by decide : 1 ≤ 12)).trans ?_
  have he : (∑ q ∈ Icc 1 (M^6), fee m 6 q^12) ≤
      (m:ℝ)^11 * ((M:ℝ)^6*(2 * (M:ℝ)^11 * m * D^12)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.shallow hm) (by positivity)) (by positivity))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [show 12 = 2*(6:ℕ) by decide,fee_eq _ _ (by decide)]
    change (m:ℝ)^11 * (q * mass m q 6) ≤ _
    gcongr
    · exact cost_nn _ _ _
    exact_mod_cast (mem_Icc.mp hq).2
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
  rw [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow]
  ring


end
end Linnik2.Rill

end

/- RillLayers -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

def bind (M J₀ n : ℕ) (B L R : ℝ) (q : ℕ) :=
  ∑ g ∈ Icc 1 M, bill (M/g) J₀ n B (L/g) R q

theorem Reservoir.slim (h : Reservoir M 6 D) (hg : 1 ≤ d) :
    (∑ q ∈ Icc 1 (M^6), fee (M/d) 6 q) ≤ 2 * D * (M:ℝ)^(95/12:ℝ) * (1/d:ℝ) := by
  have hp := h.one
  have ha : 0 < (d:ℝ) := Nat.cast_pos.mpr hg
  apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
  refine (h.light (Nat.div_le_self M d)).trans ?_
  have hx : ((M/d:ℕ):ℝ) ≤ M * (1/d:ℝ) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ ha]
    exact_mod_cast Nat.div_mul_le_self _ _
  refine le_trans (b := 2*D^12*(M:ℝ)^83*(M*(1/d:ℝ))^12) (by gcongr) ?_
  rw [mul_pow _ (1/d:ℝ),mul_pow _ (1/d:ℝ),mul_pow _ ((M:ℝ)^(95/12:ℝ)),mul_pow,
    ←Real.rpow_mul_natCast (by positivity)]
  norm_num [show (95/12:ℝ)*12=95 by norm_num,Real.rpow_ofNat]
  rw [← mul_assoc, mul_assoc (2*D^12) _ _,←pow_add]
  gcongr
  norm_num

theorem Reservoir.whole (h : Reservoir M 6 D) :
    (∑ g ∈ Icc 1 M, ∑ q ∈ Icc 1 (M^6), fee (M/g) 6 q) ≤
      2 * D * (M:ℝ)^(95/12:ℝ) * largo M := by
  have hp := h.one
  refine (sum_le_sum fun g hg => h.slim (mem_Icc.mp hg).1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (charge M) (by positivity)


end
end Linnik2.Rill

end

/- FallOne -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

lemma floor_low (x : ℤ) (hm : 0 < m) : ⌊(x:ℝ)/m⌋ * m ≤ x := by
  have hh := (le_div_iff₀ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))).mp
    (Int.floor_le ((x:ℝ)/m))
  exact_mod_cast hh

lemma floor_high (x : ℤ) (hm : 0 < m) : x < (⌊(x:ℝ)/m⌋+1)*m := by
  have hh := (div_lt_iff₀ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))).mp
    (Int.lt_floor_add_one ((x:ℝ)/m))
  exact_mod_cast hh

lemma rise (x : ℤ) (hm : 0 < m) :
    ⌊(x:ℝ)/m⌋-⌊((x-1:ℤ):ℝ)/m⌋ = if (m:ℤ) ∣ x then 1 else 0 := by
  have a := floor_low x hm
  have b := floor_high x hm
  have c := floor_low (x-1) hm
  have d := floor_high (x-1) hm
  have hp : 0 < (m:ℤ) := by exact_mod_cast hm
  apply mul_right_cancel₀ hp.ne'
  rw [sub_mul]
  rw [add_mul,one_mul] at b d
  split
  · next h =>
    obtain ⟨v,hv⟩ := h
    have he : ⌊(x:ℝ)/m⌋ = v := by
      rw [hv,Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ (by positivity),Int.floor_intCast]
    rw [one_mul,he]
    have ht : ⌊((x-1:ℤ):ℝ)/m⌋ < v := lt_of_mul_lt_mul_right
      (by rw [mul_comm v,←hv];omega) hp.le
    have hu := mul_le_mul_of_nonneg_right (show ⌊((x-1:ℤ):ℝ)/m⌋+1 ≤ v by omega) hp.le
    rw [add_mul,one_mul,mul_comm v,← hv] at hu
    rw [mul_comm v,←hv]
    omega
  · next h =>
    have he : ⌊(x:ℝ)/m⌋ * m ≠ x := fun hz => h ⟨_,hz.symm.trans (mul_comm _ _)⟩
    have h₁ : ⌊(x:ℝ)/m⌋ ≤ ⌊((x-1:ℤ):ℝ)/m⌋ := by
      apply Int.le_floor.mpr
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (by omega : ⌊(x:ℝ)/m⌋ * m ≤ x-1)
    have h₂ : ⌊((x-1:ℤ):ℝ)/m⌋ ≤ ⌊(x:ℝ)/m⌋ :=
      Int.floor_mono (div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) (by positivity))
    rw [le_antisymm h₁ h₂,sub_self,zero_mul]


end
end Linnik2.Rill

end

/- FallStrip -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

def ap (m : ℕ) (z x : ℤ) : ℝ := if (m:ℤ) ∣ x-z then 1 else 0

def strip (x : ℤ) (N : ℕ) (f : ℤ → ℝ) := ∑ j ∈ range N, f (x+(j+1:ℕ))

def delta (x : ℤ) (N A : ℕ) (f : ℤ → ℝ) :=
  strip x N f - ((N:ℝ) / A) * strip (-1) A f

lemma strip_floor (hm : 0 < m) (x z : ℤ) (N : ℕ) :
    strip x N (ap m z) = (⌊((x+(N:ℤ)-z:ℤ):ℝ)/m⌋ : ℝ) - (⌊((x-z:ℤ):ℝ)/m⌋ : ℝ) := by
  let f (n : ℕ) := (⌊((x+(n:ℤ)-z:ℤ):ℝ)/m⌋ : ℝ)
  have h (n : ℕ) : ap m z (x+(n+1:ℕ)) = f (n+1) - f n := by
    have hi := congrArg (Int.cast : ℤ → ℝ) (rise (x+(n+1:ℕ)-z) hm)
    rw [show x+↑(n+1:ℕ)-z-1=x+(n:ℤ)-z by push_cast;ring] at hi
    simpa only [f,ap,Int.cast_sub,apply_ite Int.cast,Int.cast_one,Int.cast_zero] using hi.symm
  unfold strip
  simp_rw [h]
  rw [sum_range_sub]
  simp [f]

lemma strip_saw (hm : 0 < m) (x z : ℤ) (N : ℕ) :
    strip x N (ap m z) = (N:ℝ)/m + saw ((x-z:ℝ)/m) - saw ((x+N-z:ℝ)/m) := by
  rw [strip_floor hm]
  unfold saw Int.fract
  push_cast
  ring

lemma strip_exact (hm : 0 < m) (hd : m ∣ A) (x z : ℤ) :
    strip x A (ap m z) = (A:ℝ)/m := by
  obtain ⟨i,rfl⟩ := hd
  rw [strip_saw hm,Nat.cast_mul,show ((x:ℝ)+m*i-z)/m=((x:ℝ)-z)/m+i by field_simp;ring]
  simp [saw]

lemma delta_saw (hm : 0 < m) (hd : m ∣ A) (x z : ℤ) (N : ℕ) (ha : 0 < A) :
    delta x N A (ap m z) = saw ((x-z:ℝ)/m) - saw ((x+N-z:ℝ)/m) := by
  rw [delta,strip_exact hm hd,strip_saw hm,div_mul_div_cancel₀ (by positivity)]
  ring


end
end Linnik2.Rill

end

/- FallJoin -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

lemma both_dvd (h : q.Coprime m) (x : ℤ) :
    ((↑(q*m) : ℤ) ∣ x) ↔ (q:ℤ) ∣ x ∧ (m:ℤ) ∣ x := by
  simp only [Int.natCast_dvd]
  exact ⟨fun hx => ⟨dvd_of_mul_right_dvd hx,dvd_of_mul_left_dvd hx⟩,
    fun hx => h.mul_dvd_of_dvd_of_dvd hx.1 hx.2⟩

lemma same_point (hm : (m:ℤ) ∣ w-z) (x : ℤ) :
    (m:ℤ) ∣ x-z ↔ (m:ℤ) ∣ x-w := by
  conv_lhs => rw [show x-z = x-w+(w-z) by ring]
  exact dvd_add_left hm

lemma crt (h : q.Coprime m) (hz : (m:ZMod q)*z = (a₀:ZMod q)-r₀) :
    ap q r₀ * ap m a₀ = ap (q*m) (a₀-m*z) := by
  have he : (q:ℤ) ∣ (a₀-m*z)-r₀ := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hz]
    ring
  have hf : (m:ℤ) ∣ (a₀-m*z)-a₀ := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  funext x
  simp only [Pi.mul_apply,ap,both_dvd h,same_point he x,same_point hf x,
    ite_mul,one_mul,zero_mul,←ite_and]

def key (q : ℕ) (a₀ r₀ : ℤ) (g : ℕ) := ((a₀:ZMod q)-r₀) * (g:ZMod q)⁻¹

def node (q : ℕ) (a₀ r₀ : ℤ) (g u v : ℕ) :=
  probe (key q a₀ r₀ g) u * (v:ZMod q)⁻¹

lemma node_id (hg : g.Coprime q) (hu : u₀.Coprime q) (hv : v₀.Coprime q) :
    ((↑(g*u₀*v₀) : ZMod q) * node q a₀ r₀ g u₀ v₀) = (a₀:ZMod q)-r₀ := by
  rw [node,probe,key,Nat.cast_mul,Nat.cast_mul]
  calc
    _ = ((a₀:ZMod q)-r₀) * ((g:ZMod q)*(g:ZMod q)⁻¹) * ((u₀:ZMod q)*(u₀:ZMod q)⁻¹) *
      ((v₀:ZMod q)*(v₀:ZMod q)⁻¹) := by ring
    _ = _ := by
      rw [ZMod.coe_mul_inv_eq_one g hg,ZMod.coe_mul_inv_eq_one u₀ hu,
        ZMod.coe_mul_inv_eq_one v₀ hv,mul_one,mul_one,mul_one]


end
end Linnik2.Rill

end

/- FallRoot -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

lemma key_order [NeZero q] (hg : g.Coprime q)
    (ho : M * J₀ < addOrderOf ((a₀:ZMod q)-r₀)) :
    M * J₀ < addOrderOf (key q a₀ r₀ g) := by
  refine ho.trans_le (Nat.le_of_dvd (addOrderOf_pos _) ?_)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul]
  have ht := addOrderOf_nsmul_eq_zero (key q a₀ r₀ g)
  rw [nsmul_eq_mul] at ht
  have hz := congrArg (fun z => z*(g:ZMod q)) ht
  rw [mul_assoc,key,mul_assoc,mul_comm _ (g:ZMod q),ZMod.coe_mul_inv_eq_one g hg,
    mul_one,zero_mul] at hz
  exact hz

def slide (q g : ℕ) (x a₀ : ℤ) : ℝ := ((x:ℝ)-a₀)/q/g

lemma slide_path [NeZero q] (x r₀ a₀ : ℤ) (g u v : ℕ)
    (hg : 0 < g) (hu : 0 < u) (hv : 0 < v) :
    ((x:ℝ) - (↑(a₀ - ↑(g*u*v) * (node q a₀ r₀ g u v).val : ℤ):ℝ)) /
        ((↑(q*(g*u*v)):ℝ)) =
      path (key q a₀ r₀ g) (slide q g x a₀) u v := by
  unfold path node slide
  push_cast
  have hp := NeZero.pos q
  field_simp
  ring

def loss (q : ℕ) (x r₀ a₀ : ℤ) (N A m : ℕ) :=
  delta x N A (ap q r₀ * ap m a₀)

lemma residue [NeZero q] (g u v : ℕ) (hu : u ∈ unitsUp M q) (hv : v ∈ unitsUp M q)
    (hp : 0 < g) (hg : g.Coprime q) (ha : 0 < A) (hd : q*(g*u*v) ∣ A) :
    loss q x r₀ a₀ N A (g*u*v) =
      saw (path (key q a₀ r₀ g) (slide q g x a₀) u v) -
      saw (path (key q a₀ r₀ g) (slide q g (x+N) a₀) u v) := by
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  have hu0 : 0 < u := (mem_Icc.mp hu).1
  have hv0 : 0 < v := (mem_Icc.mp hv).1
  have hh : q.Coprime (g*u*v) := ((hg.mul_left hu').mul_left hv').symm
  have hz : ((↑(g*u*v) : ZMod q) * ((↑(node q a₀ r₀ g u v).val : ℤ) : ZMod q)) =
      (a₀:ZMod q)-r₀ := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using node_id (a₀:=a₀) (r₀:=r₀) hg hu' hv'
  rw [loss,crt hh hz,delta_saw (by have := NeZero.pos q; positivity) hd _ _ _ ha,
    slide_path _ _ _ _ _ _ hp hu0 hv0,←Int.cast_natCast (R:=ℝ) N,←Int.cast_add,
    slide_path _ _ _ _ _ _ hp hu0 hv0]


end
end Linnik2.Rill

end

/- FallLimit -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

structure Batch (M J₀ n A : ℕ) (B L R : ℝ) : Prop extends Range M J₀ L R where
  turan : Turan B
  binary : M < 2^n
  pos : 0 < A
  period : ∀ d ∈ Icc 1 (M^8), d ∣ A

lemma div_scale (M : ℕ) {i : ℕ} (hi : 0 < i) :
    (M/g)^i * g ≤ M^i :=
  calc
    _ ≤ (M/g)^i * g^i := Nat.mul_le_mul_left _ (Nat.le_self_pow hi.ne' _)
    _ = (M/g*g)^i := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _

lemma Range.trim (h : Range M J₀ L R) (hg : 0 < g) :
    Range (M/g) J₀ (L/g) R := by
  have hp : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  refine ⟨?_,div_pos h.live hp,h.long,h.size⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  exact le_trans (by exact_mod_cast div_scale M (g:=g) (by decide : 0 < 8)) h.above

lemma Range.rows (h : Range M J₀ L R) (hg : 0 < g) (hq : q ≤ M^6) :
    (↑(M/g):ℝ)*↑(M/g)*q ≤ (L/g)*J₀ := by
  have hp : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  refine le_trans ?_ h.above
  have he : (M/g)*(M/g)*q*g ≤ M^8 := by
    rw [mul_right_comm,←sq]
    exact (Nat.mul_le_mul (div_scale M (by decide : 0 < 2)) hq).trans_eq
      (pow_add _ 2 6).symm
  exact_mod_cast he

lemma slide_bound [NeZero q] (hg : 0 < g) (hx : |(x:ℝ)-a₀| ≤ R*L) :
    |slide q g x a₀| * q ≤ R*(L/g) := by
  have hq := NeZero.pos q
  rw [slide,abs_div,abs_div,Nat.abs_cast,Nat.abs_cast,div_right_comm,
    div_mul_cancel₀ _ (by positivity),← mul_div_assoc]
  exact div_le_div_of_nonneg_right hx (by positivity)

lemma Batch.edge [NeZero q] (h : Batch M J₀ n A B L R)
    (hg : 0 < g) (hc : g.Coprime q) (hq : q ≤ M^6)
    (ho : M*J₀ < addOrderOf ((a₀:ZMod q)-r₀)) (hx : |(x:ℝ)-a₀| ≤ R*L)
    (hp : P ⊆ unitsUp (M/g) q) (hs : S ⊆ unitsUp (M/g) q) :
    |∑ u ∈ P, ∑ v ∈ S, saw (path (key q a₀ r₀ g) (slide q g x a₀) u v)| ≤
      bill (M/g) J₀ n B (L/g) R q :=
  (h.trim hg).full hp hs h.turan ((Nat.mul_le_mul_right _ (Nat.div_le_self M g)).trans_lt
    (key_order hc ho)) (h.rows hg hq) (slide_bound hg hx)
    ((Nat.div_le_self M g).trans_lt h.binary)


end
end Linnik2.Rill

end

/- FallCell -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

structure Cell (M J₀ q N : ℕ) (x r₀ a₀ : ℤ) (L R : ℝ) : Prop where
  size : q ≤ M^6
  order : M*J₀ < addOrderOf ((a₀:ZMod q)-r₀)
  first : |(x:ℝ)-a₀| ≤ R*L
  last : |(↑(x+N:ℤ):ℝ)-a₀| ≤ R*L

lemma fit [NeZero q] (hg : 0 < g) (hq : q ≤ M^6)
    (hu : u₀ ∈ unitsUp (M/g) q) (hv : v₀ ∈ unitsUp (M/g) q) :
    q*(g*u₀*v₀) ∈ Icc 1 (M^8) := by
  obtain ⟨hu,ha⟩ := mem_Icc.mp (mem_filter.mp hu).1
  obtain ⟨hv,hb⟩ := mem_Icc.mp (mem_filter.mp hv).1
  refine mem_Icc.mpr ⟨Nat.mul_pos (NeZero.pos _) (Nat.mul_pos (Nat.mul_pos hg hu) hv),?_⟩
  have h : g*u₀ ≤ M := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg).mp ha
  exact (Nat.mul_le_mul hq (Nat.mul_le_mul h (hb.trans (Nat.div_le_self M g)))).trans_eq
    (by ring)

theorem Batch.rectangle [NeZero q] (h : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R)
    (hg : 0 < g) (hc : g.Coprime q)
    (hp : P ⊆ unitsUp (M/g) q) (hs : S ⊆ unitsUp (M/g) q) :
    |∑ u ∈ P, ∑ v ∈ S, loss q x r₀ a₀ N A (g*u*v)| ≤
      2 * bill (M/g) J₀ n B (L/g) R q := by
  have he : ∀ u ∈ P, ∀ v ∈ S, loss q x r₀ a₀ N A (g*u*v) =
      saw (path (key q a₀ r₀ g) (slide q g x a₀) u v) -
      saw (path (key q a₀ r₀ g) (slide q g (x+N) a₀) u v) :=
    fun u hu v hv => residue g u v (hp hu) (hs hv) hg hc h.pos
      (h.period _ (fit hg e.size (hp hu) (hs hv)))
  rw [sum_congr rfl (fun u hu => sum_congr rfl (he _ hu))]
  simp only [sum_sub_distrib]
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.edge hg hc e.size e.order e.first hp hs)
    (h.edge hg hc e.size e.order e.last hp hs))


end
end Linnik2.Rill

end

/- FallRandom -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

open Skew.Screen ArithmeticFunction

abbrev Signs (M : ℕ) := Icc 1 M → Bool
def select (w : ℕ → ℝ) (z : Signs M) (n : ℕ) :=
  ∑ d ∈ n.divisors, w d * atLabel z d

lemma select_le (w : ℕ → ℝ) (hw : ∀ d, |w d| ≤ 1) (z : Signs M) (n : ℕ) :
    |select w z n| ≤ n.divisors.card := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _d ∈ n.divisors,(1:ℝ))
    (sum_le_sum ?_) (by simp))
  intro d _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw d)).trans (atLabel_abs z d)

theorem orthog (hu : u₀ ∈ Icc 1 M) (hv : 0 < v₀) :
    (𝔼 z : Signs M, select (fun d => (moebius d:ℝ)) z u₀ * select (fun _ => 1) z v₀) =
      if u₀.Coprime v₀ then 1 else 0 := by
  have ha := mem_Icc.mp hu
  have hp : 0 < u₀ := ha.1
  have he (d : ℕ) (hd : d ∈ u₀.divisors) : d ∈ Icc 1 M :=
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hp
      (Nat.dvd_of_mem_divisors hd)).trans ha.2⟩
  have hj : u₀.divisors.filter (fun d => d ∈ v₀.divisors) = (u₀.gcd v₀).divisors := by
    ext d
    simp [Nat.mem_divisors,hp.ne',hv.ne',(Nat.gcd_pos_of_pos_left v₀ hp).ne',
      Nat.dvd_gcd_iff]
  have hm : (∑ d ∈ (u₀.gcd v₀).divisors, moebius d) = if u₀.Coprime v₀ then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp only [select,one_mul,sum_mul_sum,expect_sum_comm,mul_assoc,←mul_expect]
  calc
    _ = ∑ d ∈ u₀.divisors, if d ∈ v₀.divisors then (moebius d:ℝ) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      simp only [sameLabel (he d hd),mul_ite,mul_one,mul_zero,sum_ite_eq]
    _ = _ := by
      rw [← sum_filter,hj,←Int.cast_sum,hm]
      simp


end
end Linnik2.Rill

end

/- FallCut -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {F : ℕ → ℕ → ℝ} {f h : ℕ → ℝ}

lemma signs_two (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ v ∈ S, |h v| ≤ Z)
    (hz : 0 ≤ Z) (hr : ∀ P' ⊆ P, ∀ S' ⊆ S, |∑ u ∈ P', ∑ v ∈ S', F u v| ≤ B) :
    |∑ u ∈ P, ∑ v ∈ S, f u * (h v * F u v)| ≤ 4*Z^2*B := by
  simp only [←mul_sum]
  refine (sign_split hf hz (B:=Z*(2*B)) ?_).trans_eq (by ring)
  intro P' hp
  rw [sum_comm]
  simp only [←mul_sum]
  exact sign_split hh hz fun S' hs => by rw [sum_comm]; exact hr _ hp _ hs

lemma sieve_cut (hp : P ⊆ Icc 1 M) (hs : S ⊆ Icc 1 M)
    (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ v ∈ S, |h v| ≤ Z)
    (hz : 0 ≤ Z) (hd : ∀ n ∈ Icc 1 M, (n.divisors.card:ℝ) ≤ D) (hD : 0 ≤ D)
    (hr : ∀ P' ⊆ P, ∀ S' ⊆ S, |∑ u ∈ P', ∑ v ∈ S', F u v| ≤ B) :
    |∑ u ∈ P, ∑ v ∈ S, if u.Coprime v then f u * (h v * F u v) else 0| ≤
      4*(Z*D)^2*B := by
  let a (z : Signs M) := select (fun d => (ArithmeticFunction.moebius d:ℝ)) z
  let c (z : Signs M) := select (fun _ => 1) z
  have he : (∑ u ∈ P, ∑ v ∈ S, if u.Coprime v then f u * (h v * F u v) else 0) =
      𝔼 z : Signs M, ∑ u ∈ P, ∑ v ∈ S,
        (f u * a z u) * ((h v * c z v) * F u v) := by
    simp only [expect_sum_comm]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    have hx : (𝔼 z, a z u * c z v) = if u.Coprime v then 1 else 0 :=
      orthog (hp hu) (mem_Icc.mp (hs hv)).1
    rw [show (if u.Coprime v then f u * (h v * F u v) else 0) =
      (if u.Coprime v then (1:ℝ) else 0) * (f u * (h v * F u v)) by split <;> simp,
      ←hx,expect_mul]
    refine expect_congr rfl fun z _ => ?_
    ring
  rw [he]
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun z _ =>
    signs_two (fun u hu => ?_) (fun v hv => ?_) (mul_nonneg hz hD) hr)
  · rw [abs_mul]
    exact mul_le_mul (hf u hu)
      ((select_le _ Skew.mu_le z u).trans (hd _ (hp hu))) (abs_nonneg _) hz
  rw [abs_mul]
  exact mul_le_mul (hh v hv)
    ((select_le _ (fun _ => by simp) z v).trans (hd _ (hs hv))) (abs_nonneg _) hz


end
end Linnik2.Rill

end

/- FallGcd -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

lemma units_mem {i : ℕ} : i ∈ unitsUp M q ↔ 0 < i ∧ i ≤ M ∧ i.Coprime q := by
  simp [unitsUp,Nat.succ_le_iff,and_assoc]

lemma units_factor (hg : 0 < g) :
    g*u₀ ∈ unitsUp M q ↔ g.Coprime q ∧ u₀ ∈ unitsUp (M/g) q := by
  rw [units_mem,units_mem,Nat.coprime_mul_iff_left,Nat.le_div_iff_mul_le hg,
    mul_comm u₀ g,show (0 < g * u₀ ↔ 0 < u₀) from ⟨Nat.pos_of_mul_pos_left,Nat.mul_pos hg⟩]
  tauto

def gcdSlot (M q g : ℕ) :=
  ((unitsUp M q) ×ˢ (unitsUp M q)).filter fun p => p.1.gcd p.2 = g

def reducedSlot (M q g : ℕ) :=
  ((unitsUp (M/g) q) ×ˢ (unitsUp (M/g) q)).filter fun p => p.1.Coprime p.2

lemma gcd_value (hu : u₀ ∈ unitsUp M q) (v : ℕ) :
    (u₀.gcd v) ∈ unitsUp M q := by
  obtain ⟨h,h₁,h₂⟩ := units_mem.mp hu
  exact units_mem.mpr ⟨Nat.gcd_pos_of_pos_left _ h,(Nat.gcd_le_left _ h).trans h₁,
    h₂.of_dvd_left (Nat.gcd_dvd_left _ _)⟩

lemma resized (hg : g ∈ unitsUp M q) (F : ℕ → ℕ → ℝ) :
    (∑ p ∈ gcdSlot M q g, F p.1 p.2) =
      ∑ p ∈ reducedSlot M q g, F (g*p.1) (g*p.2) := by
  obtain ⟨h,_,hc⟩ := units_mem.mp hg
  symm
  refine sum_bij (fun p _ => (g*p.1,g*p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u,v⟩ h'
    obtain ⟨huv,hd⟩ := mem_filter.mp h'
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(units_factor h).mpr ⟨hc,hu⟩,
      (units_factor h).mpr ⟨hc,hv⟩⟩,?_⟩
    rw [Nat.gcd_mul_left,hd.gcd_eq_one,mul_one]
  · rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left h (congrArg Prod.fst he))
      (Nat.eq_of_mul_eq_mul_left h (congrArg Prod.snd he))
  · rintro ⟨u,v⟩ h'
    obtain ⟨huv,hd⟩ := mem_filter.mp h'
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    change u.gcd v = g at hd
    have h₁ : g*(u/g) = u := Nat.mul_div_cancel' (hd ▸ Nat.gcd_dvd_left _ _)
    have h₂ : g*(v/g) = v := Nat.mul_div_cancel' (hd ▸ Nat.gcd_dvd_right _ _)
    refine ⟨(u/g,v/g),mem_filter.mpr ⟨mem_product.mpr ⟨((units_factor h).mp ?_).2,
      ((units_factor h).mp ?_).2⟩,?_⟩,Prod.ext h₁ h₂⟩
    · simpa [h₁] using hu
    · simpa [h₂] using hv
    · simpa [hd] using Nat.coprime_div_gcd_div_gcd (hd.symm ▸ h : 0 < u.gcd v)


end
end Linnik2.Rill

end

/- FallScale -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

lemma lcm_pair (M q : ℕ) (f h F : ℕ → ℝ) :
    (∑ i ∈ unitsUp M q, ∑ j ∈ unitsUp M q, f i * (h j * F (i.lcm j))) =
      ∑ g ∈ unitsUp M q, ∑ u ∈ unitsUp (M/g) q, ∑ v ∈ unitsUp (M/g) q,
        if u.Coprime v then f (g*u) * (h (g*v) * F (g*u*v)) else 0 := by
  let G := fun i j : ℕ => f i * (h j * F (i.lcm j))
  have hm : ∀ p ∈ (unitsUp M q ×ˢ unitsUp M q), p.1.gcd p.2 ∈ unitsUp M q :=
    fun _ hp => gcd_value (mem_product.mp hp).1 _
  have he := sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1.gcd p.2) hm
    (fun p => G p.1 p.2)
  rw [sum_product] at he
  refine he.symm.trans (sum_congr rfl fun g hg => (resized hg G).trans ?_)
  rw [reducedSlot,sum_filter,sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases hc : u.Coprime v
  · have hh := Nat.gcd_mul_lcm u v
    rw [hc.gcd_eq_one,one_mul] at hh
    simp only [G,Nat.lcm_mul_left,hh,mul_assoc]
  simp [hc]

lemma Reservoir.coeff (r : Reservoir M 6 D) {w : ℕ} (hw : w ∈ Icc 1 M) :
    (w.divisors.card : ℝ) ≤ D := by
  apply r.div
  exact Icc_subset_Icc_right ((Nat.le_self_pow (by decide : 6 ≠ 0) M).trans
    (Nat.le_add_right _ _)) hw

lemma Batch.loop [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hf : ∀ u ∈ unitsUp M q, |f u| ≤ Z) (hh : ∀ u ∈ unitsUp M q, |h u| ≤ Z)
    (hg : g ∈ unitsUp M q) :
    |∑ u ∈ unitsUp (M/g) q, ∑ v ∈ unitsUp (M/g) q, if u.Coprime v then
      f (g*u)*(h (g*v)*loss q x r₀ a₀ N A (g*u*v)) else 0| ≤
      8*(Z*D)^2 * bill (M/g) J₀ n B (L/g) R q := by
  obtain ⟨hp,_,hc⟩ := units_mem.mp hg
  have ha : unitsUp (M/g) q ⊆ Icc 1 M := (filter_subset _ _).trans
    (Icc_subset_Icc_right (Nat.div_le_self _ _))
  refine (sieve_cut ha ha (f := fun u => f (g*u)) (h := fun v => h (g*v))
    (F := fun u v => loss q x r₀ a₀ N A (g*u*v)) (fun i hi =>
      hf _ ((units_factor hp).mpr ⟨hc,hi⟩)) (fun j hj =>
      hh _ ((units_factor hp).mpr ⟨hc,hj⟩)) hz (fun _ hd => r.coeff hd)
      (zero_le_one.trans r.one) (fun _ hu _ hv => b.rectangle e hp hc hu hv)).trans_eq ?_
  ring


end
end Linnik2.Rill

end

/- FallPrimitive -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

theorem Batch.bill_nn (b : Batch M J₀ n A B L R) (q : ℕ) (hg : 0 < g) :
    0 ≤ bill (M/g) J₀ n B (L/g) R q := by
  unfold bill
  have hz := b.turan.1
  have := (b.trim hg).nonneg q
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (mul_nonneg (by linarith) this))

theorem Batch.bind_nn (b : Batch M J₀ n A B L R) (q : ℕ) :
    0 ≤ bind M J₀ n B L R q :=
  sum_nonneg fun _ hg => b.bill_nn q (mem_Icc.mp hg).1

theorem Batch.primitive [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hf : ∀ u ∈ unitsUp M q, |f u| ≤ Z) (hh : ∀ u ∈ unitsUp M q, |h u| ≤ Z) :
    |∑ i ∈ unitsUp M q, ∑ j ∈ unitsUp M q, f i * (h j * loss q x r₀ a₀ N A (i.lcm j))| ≤
      8*(Z*D)^2 * bind M J₀ n B L R q := by
  rw [lcm_pair]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun g hg =>
    b.loop e r hz hf hh hg)).trans ?_)
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ hg _ => b.bill_nn _ (mem_Icc.mp hg).1)) (by positivity)

theorem Batch.subunit [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hp : P ⊆ unitsUp M q) (hs : S ⊆ unitsUp M q)
    (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ u ∈ S, |h u| ≤ Z) :
    |∑ i ∈ P, ∑ j ∈ S, f i * (h j * loss q x r₀ a₀ N A (i.lcm j))| ≤
      8*(Z*D)^2 * bind M J₀ n B L R q := by
  have h' := b.primitive e r hz (f := fun i => if i ∈ P then f i else 0)
    (h := fun j => if j ∈ S then h j else 0)
    (by intro i _; split; exact hf _ ‹_›; simpa using hz)
    (by intro j _; split; exact hh _ ‹_›; simpa using hz)
  simp only [←mul_sum] at h' ⊢
  simp only [ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hp,inter_eq_right.mpr hs] at h'
  exact h'


end
end Linnik2.Rill

end

/- FallPorts -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

def fibre (P : Finset ℕ) (q d : ℕ) := P.filter (fun u => u.gcd q = d)
def pocket (P : Finset ℕ) (q d : ℕ) := (fibre P q d).image (fun u => u/d)
def Clean (P : Finset ℕ) (M : ℕ) := P ⊆ Icc 1 M ∧ ∀ i ∈ P, Squarefree i

lemma pair_recover (hi : u₀ ∈ fibre P q d) : d * (u₀/d) = u₀ :=
  Nat.mul_div_cancel' ((mem_filter.mp hi).2 ▸ Nat.gcd_dvd_left _ _)

lemma pocket_mem (hi : u₀ ∈ pocket P q d) : d*u₀ ∈ fibre P q d := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rwa [pair_recover hj]

lemma Clean.ok (h : Clean P M) (q d : ℕ) : pocket P q d ⊆ unitsUp M q := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨hjj,rfl⟩ := mem_filter.mp hj
  have he := mem_Icc.mp (h.1 hjj)
  exact units_mem.mpr ⟨Nat.div_pos (Nat.gcd_le_left _ he.1) (Nat.gcd_pos_of_pos_left _ he.1),
    (Nat.div_le_self _ _).trans he.2,Nat.coprime_div_gcd_of_squarefree (h.2 j hjj)⟩

lemma distribute [NeZero q] (P : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ P, f i) = ∑ d ∈ q.divisors, ∑ u ∈ pocket P q d, f (d*u) := by
  have hs : ∀ i ∈ P, i.gcd q ∈ q.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne q⟩
  rw [← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun d _ => ?_
  have ht : Set.InjOn (fun i => i/d) (fibre P q d) := fun i hi j hj he =>
    (pair_recover hi).symm.trans ((congrArg (fun v => d*v) he).trans (pair_recover hj))
  rw [pocket,sum_image ht]
  exact sum_congr rfl fun i hi => by rw [pair_recover hi]


end
end Linnik2.Rill

end

/- FallFold -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

lemma ap_lcm (m n : ℕ) (a₀ z : ℤ) :
    ap (m.lcm n) a₀ z = ap m a₀ z * ap n a₀ z := by
  simp only [ap,Int.natCast_dvd,Nat.lcm_dvd_iff,ite_mul,one_mul,zero_mul,←ite_and]

lemma ap_factor (hc : Squarefree (d*u₀)) (hd : d ∣ q) (hz : (q:ℤ) ∣ z-r₀) :
    ap (d*u₀) a₀ z = (if (d:ℤ) ∣ r₀-a₀ then 1 else 0) * ap u₀ a₀ z := by
  have ha : (d:ℤ) ∣ z-r₀ := dvd_trans (Int.natCast_dvd_natCast.mpr hd) hz
  have he : (d:ℤ) ∣ r₀-a₀ ↔ (d:ℤ) ∣ z-a₀ := by
    conv_rhs => rw [show z-a₀=z-r₀+(r₀-a₀) by ring]
    exact (dvd_add_right ha).symm
  simp only [ap,both_dvd (Nat.coprime_of_squarefree_mul hc),he,
    ite_mul,one_mul,zero_mul,←ite_and]

lemma loss_factor (hd : d ∣ q) (hl : l ∣ q)
    (hu : Squarefree (d*u₀)) (hv : Squarefree (l*v₀)) :
    loss q x r₀ a₀ N A ((d*u₀).lcm (l*v₀)) =
      (if (d:ℤ) ∣ r₀-a₀ then 1 else 0) *
        ((if (l:ℤ) ∣ r₀-a₀ then 1 else 0) * loss q x r₀ a₀ N A (u₀.lcm v₀)) := by
  let c (f : ℕ) : ℝ := if (f:ℤ) ∣ r₀-a₀ then 1 else 0
  have he : ap q r₀ * ap ((d*u₀).lcm (l*v₀)) a₀ =
      fun w => c d * (c l * (ap q r₀ * ap (u₀.lcm v₀) a₀) w) := by
    funext z
    simp only [Pi.mul_apply,ap_lcm]
    by_cases hz : (q:ℤ) ∣ z-r₀
    · rw [ap_factor hu hd hz,ap_factor hv hl hz]
      unfold c
      ring
    simp [ap,hz]
  rw [loss,loss,he]
  unfold delta strip
  simp only [←mul_sum,c]
  ring


end
end Linnik2.Rill

end

/- FallPanel -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

theorem Batch.panel [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hp : Clean P M) (hs : Clean S M) (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ v ∈ S, |h v| ≤ Z)
    (hd : d ∈ q.divisors) (hl : l ∈ q.divisors) :
    |∑ u ∈ pocket P q d, ∑ v ∈ pocket S q l, f (d*u) *
      (h (l*v) * loss q x r₀ a₀ N A ((d*u).lcm (l*v)))| ≤
      8*(Z*D)^2 * bind M J₀ n B L R q := by
  have h1 : ∀ u ∈ pocket P q d, d*u ∈ P := fun _ hu =>
    (mem_filter.mp (pocket_mem hu)).1
  have h2 : ∀ v ∈ pocket S q l, l*v ∈ S := fun _ hv =>
    (mem_filter.mp (pocket_mem hv)).1
  have hb := b.subunit e r hz (hp.ok q d) (hs.ok q l)
    (f := fun u => f (d*u)) (h := fun v => h (l*v))
    (fun _ hu => hf _ (h1 _ hu)) (fun _ hv => hh _ (h2 _ hv))
  let p (i : ℕ) : ℝ := if (i:ℤ) ∣ r₀-a₀ then 1 else 0
  have hn : ∀ i, |p i| ≤ 1 := fun i => by unfold p;split <;> norm_num
  refine le_trans (b := |p d * p l *
    (∑ u ∈ pocket P q d, ∑ v ∈ pocket S q l,
      f (d*u) * (h (l*v) * loss q x r₀ a₀ N A (u.lcm v)))|) ?_ ?_
  · apply le_of_eq
    congr 1
    simp only [mul_sum]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [loss_factor (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hl)
      (hp.2 _ (h1 u hu)) (hs.2 _ (h2 v hv))]
    unfold p
    ring
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (hn d)).trans (hn l))).trans hb


end
end Linnik2.Rill

end

/- FallWidth -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

lemma Reservoir.modulus (r : Reservoir M 6 D) [NeZero q] (hq : q ≤ M^6) :
    (q.divisors.card:ℝ) ≤ D :=
  r.div _ (mem_Icc.mpr ⟨NeZero.pos q, hq.trans (Nat.le_add_right _ _)⟩)

theorem Batch.shelf [NeZero q] (b : Batch M J₀ n A B L R)
    (e : Cell M J₀ q N x r₀ a₀ L R) (r : Reservoir M 6 D) (hz : 0 ≤ Z)
    (hp : Clean P M) (hs : Clean S M) (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ v ∈ S, |h v| ≤ Z) :
    |∑ u ∈ P, ∑ v ∈ S, f u * (h v * loss q x r₀ a₀ N A (u.lcm v))| ≤
      8*Z^2*D^4 * bind M J₀ n B L R q := by
  rw [distribute (q:=q) P]
  simp_rw [distribute (q:=q) S]
  let K := 8*(Z*D)^2*bind M J₀ n B L R q
  have he (d : ℕ) (hd : d ∈ q.divisors) :
      |∑ u ∈ pocket P q d, ∑ l ∈ q.divisors, ∑ v ∈ pocket S q l,
        f (d*u) * (h (l*v) * loss q x r₀ a₀ N A ((d*u).lcm (l*v)))| ≤
        ∑ _l ∈ q.divisors, K := by
    rw [sum_comm]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hl =>
      b.panel e r hz hp hs hf hh hd hl)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hq := r.modulus e.size
  have hk : 0 ≤ K := mul_nonneg (by positivity) (b.bind_nn q)
  refine le_trans (b := D*(D*K)) ?_ (le_of_eq (by unfold K;ring))
  exact mul_le_mul hq (mul_le_mul_of_nonneg_right hq hk) (by positivity)
    (zero_le_one.trans r.one)


end
end Linnik2.Rill

end

/- WadeBase -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

def site (W : ℕ) (v : I → ℕ) := W.lcm (univ.lcm v)

def Meets (W : ℕ) (w : ℤ) (a₁ : I → ℤ) (v : I → ℕ) (r₀ : ℤ) : Prop :=
  (W:ℤ) ∣ r₀-w ∧ ∀ i, (v i:ℤ) ∣ r₀-a₁ i

lemma site_dvd :
    (↑(site W v):ℤ) ∣ x ↔ (W:ℤ) ∣ x ∧ ∀ i, (v i:ℤ) ∣ x := by
  simp only [site,Int.natCast_dvd,Nat.lcm_dvd_iff,Finset.lcm_dvd_iff,mem_univ,true_implies]

lemma site_left (W : ℕ) (v : I → ℕ) : W ∣ site W v := Nat.dvd_lcm_left _ _

lemma site_right (W : ℕ) (v : I → ℕ) (i : I) : v i ∣ site W v :=
  dvd_trans (Finset.dvd_lcm (mem_univ i)) (Nat.dvd_lcm_right _ _)

lemma site_ok (hn : Fintype.card I = 6) (hw : 0 < W) (hM : W*m^6 ≤ M^6)
    (hv : v ∈ box I m) : site W v ∈ Icc 1 (M^6) := by
  have he : site W v ∣ W*(∏ i, v i) := Nat.lcm_dvd
    (dvd_mul_right _ _) ((Finset.lcm_dvd fun i hi =>
      dvd_prod_of_mem v hi).trans (dvd_mul_left _ _))
  have hp : 0 < W * ∏ i, v i := Nat.mul_pos hw (prod_pos fun i _ => (box_mem.mp hv i).1)
  refine mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he hp,(Nat.le_of_dvd hp he).trans ?_⟩
  refine le_trans (Nat.mul_le_mul_left _ (Finset.prod_le_prod (g:=fun _ => m) fun i _ =>
    (box_mem.mp hv i).2)) ?_
  rwa [prod_const,card_univ,hn]

lemma congruent (h : Meets W w a₁ v r₀) :
    Meets W w a₁ v x ↔ (↑(site W v):ℤ) ∣ x-r₀ := by
  rw [site_dvd,Meets,same_point h.1]
  exact and_congr_right' (forall_congr' fun i => same_point (h.2 i) x)


end
end Linnik2.Rill

end

/- WadePair -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

def room (M d : ℕ) (i₁ i₂ : I) (i : I) : Finset ℕ :=
  if i ∈ ({i₁,i₂} : Finset I) then d.divisors else Icc 1 M

def zone (M d : ℕ) (i₁ i₂ : I) : Finset (I → ℕ) :=
  Fintype.piFinset (room M d i₁ i₂)

lemma room_count (M d : ℕ) (hn : Fintype.card I = 6) (hi : i₁ ≠ i₂) :
    (zone M d i₁ i₂).card = d.divisors.card^2 * M^4 := by
  let S := ({i₁,i₂}:Finset I)
  have hs : S.card = 2 := by simp [S,hi]
  have ht : (univ \ S).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hn,hs]
  rw [zone,Fintype.card_piFinset,←prod_inter_mul_prod_sdiff univ S,univ_inter]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [←hs,← prod_const]
    exact prod_congr rfl fun i hi => by rw [room,ite_eq_left hi]
  rw [←ht,←prod_const]
  exact prod_congr rfl fun i hi => by
    rw [room,ite_eq_right (mem_sdiff.mp hi).2,Nat.card_Icc,Nat.add_sub_cancel]

def danger (M J₀ δ : ℕ) (i₁ i₂ : I) :=
  (Icc 1 (M*J₀)).biUnion fun d => zone M (d*δ) i₁ i₂

lemma danger_bound (hn : Fintype.card I = 6) (hi : i₁ ≠ i₂) {δ : ℕ}
    (hd : ∀ d ∈ Icc 1 (M*J₀), ((d*δ).divisors.card:ℝ) ≤ D) :
    ((danger M J₀ δ i₁ i₂).card:ℝ) ≤ M^5 * (J₀:ℝ) * D^2 := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (b := ∑ _d ∈ Icc 1 (M*J₀), D^2 * (M:ℝ)^4) (sum_le_sum ?_) ?_
  · intro d hh
    rw [room_count _ _ hn hi,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hd d hh) 2) (by positivity)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  exact le_of_eq (by ring)


end
end Linnik2.Rill

end

/- WadeOrder -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

lemma Meets.forced (e : Meets W w a₁ v r₀) {j : ℕ}
    (ht : j • ((a₀:ZMod (site W v))-r₀) = 0) (i : I) :
    v i ∣ j * (a₀ - a₁ i).natAbs := by
  have hd : (↑(site W v):ℤ) ∣ (j:ℤ)*(a₀-r₀) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact (nsmul_eq_mul _ _).symm.trans ht
  have hh : (↑(v i):ℤ) ∣ (j:ℤ)*(a₀-a₁ i) := by
    rw [show a₀-a₁ i = a₀-r₀+(r₀-a₁ i) by ring,mul_add]
    exact dvd_add (((site_dvd.mp hd).2 i)) (dvd_mul_of_dvd_right (e.2 i) j)
  simpa only [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] using hh

theorem Meets.order [NeZero (site W v)] (e : Meets W w a₁ v r₀)
    (hv : v ∈ box I M)
    (he : a₁ i₁ = a₁ i₂) (hn : a₀ ≠ a₁ i₁)
    (ho : v ∉ danger M J₀ (a₀-a₁ i₁).natAbs i₁ i₂) :
    M*J₀ < addOrderOf ((a₀:ZMod (site W v))-r₀) := by
  by_contra! lt
  apply ho
  let t := (a₀:ZMod (site W v))-r₀
  have ht : 0 < addOrderOf t := addOrderOf_pos _
  refine mem_biUnion.mpr ⟨addOrderOf t,mem_Icc.mpr ⟨ht,lt⟩,
    Fintype.mem_piFinset.mpr fun i => ?_⟩
  rw [room]
  split
  · next hi =>
    have hz : a₁ i₁ = a₁ i := by
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · rfl
      exact he
    apply Nat.mem_divisors.mpr
    refine ⟨?_,(mul_pos ht (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn))).ne'⟩
    rw [hz]
    exact e.forced (addOrderOf_nsmul_eq_zero t) i
  exact mem_Icc.mpr (box_mem.mp hv i)


end
end Linnik2.Rill

end

/- WadeSmall -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

lemma ap_congr (hm : (m:ℤ) ∣ y-x) : ap m x = ap m y := by
  funext z
  simp only [ap,same_point hm z]

lemma delta_zero (x : ℤ) (N A : ℕ) : delta x N A 0 = 0 := by simp [delta,strip]

theorem Batch.short [NeZero q] (b : Batch M J₀ n A B L R) (hq : q ≤ M^6)
    (hM : m ∈ Icc 1 (M^2)) : |loss q x r₀ a₀ N A m| ≤ 2 := by
  by_cases he : ∃ y, (q:ℤ) ∣ y-r₀ ∧ (m:ℤ) ∣ y-a₀
  · obtain ⟨y,hy,hz⟩ := he
    have he' : ap q r₀ * ap m a₀ = ap (q.lcm m) y := by
      rw [ap_congr hy,ap_congr hz]
      exact funext fun t => (ap_lcm _ _ _ t).symm
    obtain ⟨hm,ht⟩ := mem_Icc.mp hM
    have hl := Nat.lcm_pos (NeZero.pos q) (show 0 < m from hm)
    have hi : q.lcm m ∈ Icc 1 (M^8) := mem_Icc.mpr ⟨hl,(Nat.lcm_le_mul (NeZero.pos q) hm).trans
      ((Nat.mul_le_mul hq ht).trans_eq (pow_add M 6 2).symm)⟩
    rw [loss,he',delta_saw hl (b.period _ hi) _ _ _ b.pos]
    exact (abs_sub _ _).trans ((add_le_add (saw_small _) (saw_small _)).trans_eq (by norm_num))
  have he' : ap q r₀ * ap m a₀ = 0 := by
    funext y
    simp only [Pi.mul_apply,ap,ite_mul,one_mul,zero_mul,←ite_and,Pi.zero_apply]
    exact ite_eq_right (fun h => he ⟨y,h⟩)
  rw [loss,he',delta_zero,abs_zero]
  norm_num

lemma Clean.length (p : Clean P M) : P.card ≤ M :=
  (card_le_card p.1).trans (by simp [Nat.card_Icc])

theorem Batch.crude [NeZero q] (b : Batch M J₀ n A B L R) (hq : q ≤ M^6)
    (hp : Clean P M) (hs : Clean S M)
    (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ v ∈ S, |h v| ≤ Z) (hz : 0 ≤ Z) :
    |∑ u ∈ P, ∑ v ∈ S, f u * (h v * loss q x r₀ a₀ N A (u.lcm v))| ≤
      2 * Z^2 * M^2 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ _u ∈ P, ∑ _v ∈ S, Z*(Z*2)) (sum_le_sum ?_) ?_)
  · intro u hu
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (hp.1 hu)
    obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp (hs.1 hv)
    have ha : u.lcm v ∈ Icc 1 (M^2) :=
      mem_Icc.mpr ⟨Nat.lcm_pos hu₁ hv₁, (Nat.lcm_le_mul hu₁ hv₁).trans
        ((Nat.mul_le_mul hu₂ hv₂).trans_eq (sq M).symm)⟩
    rw [abs_mul,abs_mul]
    exact mul_le_mul (hf _ hu) (mul_le_mul (hh _ hv) (b.short hq ha)
      (abs_nonneg _) hz) (by positivity) hz
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  have ha := hp.length
  have hb := hs.length
  refine le_trans (b := (M:ℝ)*(M*(Z*(Z*2)))) (by gcongr) ?_
  exact le_of_eq (by ring)


end
end Linnik2.Rill

end

/- WadeTotal -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

def cap (M J₀ n : ℕ) (B D L R : ℝ) := n*((n:ℝ)*((B+1)*
  (4*L*largo M*largo (M^6)+largo J₀*((1+8*R)*(2*D*((M:ℝ)^(95/12:ℝ))*largo M)))))

lemma repeat_sum (M : ℕ) (h : 0 < L) :
    (∑ g ∈ Icc 1 M, ∑ q ∈ Icc 1 (M^6), 4*(L/g)/q) ≤
      4*L*largo M*largo (M^6) := by
  have he (g q : ℕ) : 4*(L/g)/q=4*L*(1/(g:ℝ))*(1/(q:ℝ)) := by ring
  simp only [he,←mul_sum,←sum_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (charge _) (by positivity))
    (charge _) (by positivity) ?_
  exact mul_nonneg (by positivity) ((sum_nonneg fun _ _ => by positivity).trans (charge _))

theorem Batch.cap (h : Batch M J₀ n A B L R) (r : Reservoir M 6 D) :
    (∑ q ∈ Icc 1 (M^6), bind M J₀ n B L R q) ≤ Rill.cap M J₀ n B D L R := by
  have hb := h.turan.1
  have hr := h.size
  have hl := largo_one h.long
  unfold bind bill tax Rill.cap
  rw [sum_comm]
  simp only [←mul_sum,sum_add_distrib]
  gcongr
  · exact repeat_sum M h.live
  · exact r.whole

lemma spread (hn : Fintype.card I = 6) (hq : 0 < q)
    {S : Finset (I → ℕ)} (r : Reservoir M 6 D)
    (hm : ∀ v ∈ S, site W v = q) (hu : q ≤ M^6) :
    (S.card : ℝ) ≤ D^6 := by
  have : NeZero q := ⟨hq.ne'⟩
  have he : S ⊆ Fintype.piFinset (fun _ : I => q.divisors) := by
    intro v hv
    refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_,hq.ne'⟩
    exact (site_right W v i).trans (hm v hv).dvd
  refine le_trans (Nat.cast_le.mpr (card_le_card he)) ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,hn,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (r.modulus hu) _


end
end Linnik2.Rill

end

/- WadeCounts -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {E : Finset (I → ℕ)}

theorem Batch.accumulate (b : Batch M J₀ n A B L R) (r : Reservoir M 6 D)
    (hn : Fintype.card I = 6) (hp : ∀ v ∈ E, site W v ∈ Icc 1 (M^6)) :
    (∑ v ∈ E, bind M J₀ n B L R (site W v)) ≤ D^6*Rill.cap M J₀ n B D L R := by
  rw [←sum_fiberwise_of_maps_to hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.cap r) (by
    have := r.one; positivity))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  simp_rw [show (∑ v ∈ E.filter (fun v => site W v = q), bind M J₀ n B L R (site W v)) =
    ∑ _v ∈ E.filter (fun v => site W v = q), bind M J₀ n B L R q from
    sum_congr rfl fun _ hv => congrArg _ (mem_filter.mp hv).2]
  rw [sum_const,nsmul_eq_mul]
  obtain ⟨h,hu⟩ := mem_Icc.mp hq
  exact mul_le_mul_of_nonneg_right (spread hn h r (fun _ hv => (mem_filter.mp hv).2) hu)
    (b.bind_nn q)

def blockCost (M J₀ n : ℕ) (B D L R Z : ℝ) :=
  Z^6 * ((8*Z^2*D^4)*(D^6*cap M J₀ n B D L R) +
    M^5 * (J₀:ℝ) * D^2 * (2*Z^2*M^2))

theorem Batch.piles (b : Batch M J₀ n A B L R) (r : Reservoir M 6 D)
    (hn : Fintype.card I = 6) (hp : ∀ v ∈ E, site W v ∈ Icc 1 (M^6))
    {δ : ℕ} (hnz : i₁ ≠ i₂) (hd : ∀ d ∈ Icc 1 (M*J₀), ((d*δ).divisors.card : ℝ) ≤ D)
    (Z : ℝ) :
    (∑ v ∈ E, Z^6 * (8*Z^2*D^4 * bind M J₀ n B L R (site W v) +
      if v ∈ danger M J₀ δ i₁ i₂ then 2*Z^2*M^2 else 0)) ≤ blockCost M J₀ n B D L R Z := by
  rw [←mul_sum,sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul,blockCost]
  have ha : 0 ≤ Z^2 := sq_nonneg _
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (b.accumulate r hn hp) (by positivity))
    (mul_le_mul_of_nonneg_right ?_ (by positivity))) (Even.pow_nonneg (by decide) _)
  exact le_trans (Nat.cast_le.mpr (card_le_card fun _ hv => (mem_filter.mp hv).2))
    (danger_bound hn hnz hd)


end
end Linnik2.Rill

end

/- WadeProducts -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

def net (P : Finset ℕ) (f : ℕ → ℝ) (a₀ y : ℤ) :=
  ∑ d ∈ P, f d * ap d a₀ y

def line (W : ℕ) (w : ℤ) (a₁ : I → ℤ) (v : I → ℕ) (y : ℤ) :=
  ap W w y * ∏ i, ap (v i) (a₁ i) y

lemma line_spec : line W w a₁ v y = if Meets W w a₁ v y then 1 else 0 := by
  by_cases hm : (W:ℤ) ∣ y-w
  · rw [line,Meets,ap,ite_eq_left hm,one_mul,and_iff_right hm]
    split
    · next he => exact prod_eq_one (fun i _ => ite_eq_left (he i))
    · next he =>
      push Not at he
      obtain ⟨i,hi⟩ := he
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp [line,Meets,ap,hm]

lemma collapse (hm : Meets W w a₁ v r₀) :
    line W w a₁ v = ap (site W v) r₀ := by
  funext y
  rw [line_spec,congruent hm,ap]
  split_ifs <;> rfl

lemma missing (hm : ¬ ∃ z, Meets W w a₁ v z) : line W w a₁ v = 0 := by
  funext y
  rw [line_spec,ite_eq_right (fun h => hm ⟨_,h⟩),Pi.zero_apply]

omit [Fintype I] in
lemma linear (x : ℤ) (N A : ℕ) (P : Finset I) (c : I → ℝ) (f : I → ℤ → ℝ) :
    delta x N A (fun y => ∑ i ∈ P, c i * f i y) =
      ∑ i ∈ P, c i * delta x N A (f i) := by
  have he (x : ℤ) (N : ℕ) :
      strip x N (fun y => ∑ i ∈ P, c i * f i y) = ∑ i ∈ P, c i * strip x N (f i) := by
    unfold strip
    rw [sum_comm]
    simp only [mul_sum]
  rw [delta,he,he,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  unfold delta
  ring

lemma line_bill (hm : Meets W w a₁ v r₀) :
    delta x N A (line W w a₁ v * (net P f a₀ * net S h a₀)) =
      ∑ u ∈ P, ∑ j ∈ S, f u * (h j * loss (site W v) x r₀ a₀ N A (u.lcm j)) := by
  have he : line W w a₁ v * (net P f a₀ * net S h a₀) =
      fun y => ∑ u ∈ P, f u * ∑ j ∈ S,
        h j * (ap (site W v) r₀ * ap (u.lcm j) a₀) y := by
    funext y
    simp only [collapse hm,Pi.mul_apply,net,ap_lcm,sum_mul_sum]
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [he,linear]
  refine sum_congr rfl fun u _ => ?_
  rw [linear,mul_sum]
  rfl


end
end Linnik2.Rill

end

/- WadeHinge -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}


variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

structure Board (M J₀ n A N : ℕ) (x : ℤ) (B D L R Z : ℝ)
    (a₁ : I → ℤ) (a₀ : ℤ) (i₁ i₂ : I) : Prop where
  b : Batch M J₀ n A B L R
  r : Reservoir M 6 D
  first : |(x:ℝ)-a₀| ≤ R*L
  last : |(↑(x+N:ℤ):ℝ)-a₀| ≤ R*L
  six : Fintype.card I = 6
  apart : i₁ ≠ i₂
  same : a₁ i₁ = a₁ i₂
  diff : a₀ ≠ a₁ i₁
  pay : ∀ d ∈ Icc 1 (M*J₀), ((d*(a₀-a₁ i₁).natAbs).divisors.card:ℝ) ≤ D
  bound : 0 ≤ Z

variable (b : Board M J₀ n A N x B D L R Z a₁ a₀ i₁ i₂)
include b in
theorem Board.hinge (w : ℤ) (hw : site W v ∈ Icc 1 (M^6)) (hv : v ∈ box I M)
    (hp : Clean P M) (hs : Clean S M)
    (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ u ∈ S, |h u| ≤ Z) :
    |delta x N A (line W w a₁ v * (net P f a₀ * net S h a₀))| ≤
      8*Z^2*D^4 * bind M J₀ n B L R (site W v) +
      if v ∈ danger M J₀ (a₀-a₁ i₁).natAbs i₁ i₂ then 2*Z^2*M^2 else 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hw
  have : NeZero (site W v) := ⟨Nat.ne_of_gt hl⟩
  have ht := b.b.bind_nn (site W v)
  have hz : 0 ≤ 8*Z^2*D^4 * bind M J₀ n B L R (site W v) :=
    mul_nonneg (by positivity) ht
  by_cases he : ∃ r₀, Meets W w a₁ v r₀
  · obtain ⟨r₀,hr⟩ := he
    rw [line_bill hr]
    split
    · exact le_add_of_nonneg_of_le hz (b.b.crude hu hp hs hf hh b.bound)
    · next hk =>
      rw [add_zero]
      exact b.b.shelf ⟨hu,hr.order hv b.same b.diff hk,b.first,b.last⟩ b.r b.bound hp hs hf hh
  rw [missing he,zero_mul,delta_zero,abs_zero]
  exact add_nonneg hz (by split <;> positivity)


end
end Linnik2.Rill

end

/- WadeTerms -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}


variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

def run (W : ℕ) (w : ℤ) (a₁ : I → ℤ) (P : Finset ℕ) (f : I → ℕ → ℝ)
    (y : ℤ) := ap W w y * ∏ i, net P (f i) (a₁ i) y

def tag (f : I → ℕ → ℝ) (v : I → ℕ) := ∏ i, f i (v i)

def cells (I : Type) [Fintype I] (P : Finset ℕ) :=
  Fintype.piFinset fun _ : I => P

variable {Y₀ : Finset ℕ} {F₀ : I → ℕ → ℝ}

lemma tag_price (hn : Fintype.card I = 6) (hv : v ∈ cells I Y₀)
    (hf : ∀ i, ∀ d ∈ Y₀, |F₀ i d| ≤ Z) : |tag F₀ v| ≤ Z^6 := by
  rw [tag,abs_prod]
  refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
    (fun i _ => hf i _ (Fintype.mem_piFinset.mp hv i))).trans_eq ?_
  rw [prod_const,card_univ,hn]

lemma cell_maps (hy : Y₀ ⊆ Icc 1 m) (hv : v ∈ cells I Y₀) : v ∈ box I m :=
  Fintype.mem_piFinset.mpr fun i => hy (Fintype.mem_piFinset.mp hv i)

lemma terms (W : ℕ) (w : ℤ) (a₁ : I → ℤ) (P : Finset ℕ) (f : I → ℕ → ℝ)
    (G : ℤ → ℝ) :
    run W w a₁ P f * G =
      fun y => ∑ v ∈ cells I P, tag f v * (line W w a₁ v * G) y := by
  funext y
  simp only [run,Pi.mul_apply,net,line,tag,cells]
  rw [←sum_prod_piFinset P (fun i j => f i j * ap j (a₁ i) y)]
  simp only [prod_mul_distrib,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma expand_delta (W : ℕ) (w : ℤ) (a₁ : I → ℤ) (P : Finset ℕ) (f : I → ℕ → ℝ)
    (G : ℤ → ℝ) :
    delta x N A (run W w a₁ P f * G) =
      ∑ v ∈ cells I P, tag f v * delta x N A (line W w a₁ v * G) := by
  rw [terms,linear]


end
end Linnik2.Rill

end

/- WadeResult -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}


variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

variable {x y z w c a₀ r₀ : ℤ} {u₀ v₀ g l : ℕ}

variable {f h : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

variable {W : ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

theorem Board.eight (b : Board M J₀ n A N x B D L R Z a₁ a₀ i₁ i₂)
    {Y₀ : Finset ℕ} {F₀ : I → ℕ → ℝ}
    (hw : 0 < W) (hm : m ≤ M) (hM : W*m^6 ≤ M^6) (w : ℤ)
    (hy : Y₀ ⊆ Icc 1 m) (hp : Clean P M) (hs : Clean S M)
    (hc : ∀ i, ∀ d ∈ Y₀, |F₀ i d| ≤ Z)
    (hf : ∀ u ∈ P, |f u| ≤ Z) (hh : ∀ u ∈ S, |h u| ≤ Z) :
    |delta x N A (run W w a₁ Y₀ F₀ * (net P f a₀ * net S h a₀))| ≤
      blockCost M J₀ n B D L R Z := by
  have hsit : ∀ v ∈ cells I Y₀, site W v ∈ Icc 1 (M^6) :=
    fun _ hv => site_ok b.six hw hM (cell_maps hy hv)
  rw [expand_delta]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (b.b.piles b.r b.six hsit b.apart b.pay Z))
  refine sum_le_sum fun v hv => ?_
  rw [abs_mul]
  exact mul_le_mul (tag_price b.six hv hc)
    (b.hinge w (hsit v hv) (cell_maps (hy.trans (Icc_subset_Icc_right hm)) hv)
      hp hs hf hh) (abs_nonneg _) (by have := b.bound; positivity)


end
end Linnik2.Rill

end

/- ValeFee -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

structure Slope (M J₀ n : ℕ) (B T : ℝ) : Prop where
  tall : 16 ≤ T
  top : 1 ≤ M
  close : (M:ℝ) ≤ T^12612
  one : 1 ≤ J₀
  small : (J₀:ℝ) ≤ T^1500
  cuts : 0 ≤ B
  above : B+1 ≤ T
  width : (n:ℝ) ≤ T
  costs : largo (M^6) ≤ T
  costs' : largo M ≤ T
  ratio : largo J₀ ≤ T

lemma Slope.rate (s : Slope M J₀ n B T) : (M:ℝ)^(95/12:ℝ) ≤ T^99845 := by
  have h : 0 < T := lt_of_lt_of_le (by norm_num) s.tall
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) s.close (by norm_num :
    (0:ℝ) ≤ 95/12)).trans_eq ?_
  rw [←Real.rpow_natCast_mul h.le,←Real.rpow_natCast T 99845]
  congr 1
  norm_num

lemma Slope.ratioCost (s : Slope M J₀ n B T) :
    largo J₀ * ((1+8*T^72)*(2*T*((M:ℝ)^(95/12:ℝ))*largo M)) ≤ T^99922 := by
  have hp := s.tall
  have ht : 1 ≤ T := by linarith
  have h₁ : 1+8*T^72 ≤ T^73 := by
    rw [show (73:ℕ) = 72+1 by decide,pow_succ T 72]
    nlinarith [(one_le_pow₀ ht : 1 ≤ T^72),mul_le_mul_of_nonneg_right hp (pow_nonneg (by linarith : 0 ≤ T) 72)]
  have h₂ : 2*T ≤ T^2 := by nlinarith
  have h3 : 0 ≤ largo M := zero_le_one.trans (largo_one s.top)
  have h4 := s.rate
  have h5 := s.costs'
  have h6 := s.ratio
  refine le_trans (b:= T*(T^73*(T^2*T^99845*T))) ?_ (le_of_eq ?_)
  · gcongr
  rw [←pow_add,←pow_succ,←pow_add,←pow_succ']


end
end Linnik2.Rill

end

/- ValePrice -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

lemma tSum {u v : ℝ} {i : ℕ} (ht : 2 ≤ T) (hu : u ≤ T^i) (hv : v ≤ T^i) :
    u+v ≤ T^(i+1) := by
  rw [pow_succ']
  exact (add_le_add hu hv).trans (by rw [←two_mul]; exact mul_le_mul_of_nonneg_right ht (pow_nonneg (by linarith : 0 ≤ T) i))

lemma Slope.upper (s : Slope M J₀ n B T) :
    cap M J₀ n B T (T^99930) (T^72) ≤ T^99937 := by
  have hp := s.tall
  have ht : 1 ≤ T := by linarith
  have h4 : 4*T^99930*largo M*largo (M^6) ≤ T^99933 := by
    have hv : 0 ≤ largo (M^6) := zero_le_one.trans (largo_one (Nat.one_le_pow _ _ s.top))
    have hu : 0 ≤ largo M := zero_le_one.trans (largo_one s.top)
    have h₁ := s.costs
    have h₂ := s.costs'
    refine le_trans (b:=T*T^99930*T*T) ?_ (le_of_eq ?_)
    · gcongr
      linarith
    rw [←pow_succ',←pow_succ,←pow_succ]
  have hn := tSum (by linarith : 2 ≤ T) h4 (s.ratioCost.trans
    (pow_le_pow_right₀ ht (by decide : 99922 ≤ 99933)))
  have hc := s.cuts
  have hw := s.width
  have ha := s.above
  unfold cap
  refine le_trans (b:=T*(T*(T*T^(99933+1)))) ?_ (le_of_eq ?_)
  · have h₀ := zero_le_one.trans ht
    have h₁ := pow_nonneg h₀ (99933+1)
    have hl := (mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ B+1)).trans
      (mul_le_mul_of_nonneg_right ha h₁)
    have hi := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans
      (mul_le_mul_of_nonneg_right hw (mul_nonneg h₀ h₁))
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans
      (mul_le_mul_of_nonneg_right hw (mul_nonneg h₀ (mul_nonneg h₀ h₁)))
  rw [←pow_succ',←pow_succ',←pow_succ']

end
end Linnik2.Rill

end

/- ValeTotal -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

lemma Slope.good (s : Slope M J₀ n B T) :
    (T^3)^6*((8*(T^3)^2*T^4)*(T^6*cap M J₀ n B T (T^99930) (T^72))) ≤ T^99972 := by
  have hp := s.tall
  have ht : 1 ≤ T := by linarith
  have hv := mul_le_mul_of_nonneg_left s.upper (pow_nonneg (zero_le_one.trans ht) 6)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 8*(T^3)^2*T^4)) (by positivity : 0 ≤ (T^3)^6)).trans ?_
  have he : (8:ℝ) ≤ T := by linarith
  refine le_trans (b:=(T^3)^6*((T*(T^3)^2*T^4)*(T^6*T^99937))) ?_ (le_of_eq ?_)
  · gcongr
  rw [←pow_mul,←pow_mul,←pow_succ',←pow_add,←pow_add,←pow_add,←pow_add]

lemma Slope.bad (s : Slope M J₀ n B T) :
    (T^3)^6*((M:ℝ)^5*J₀*T^2*(2*(T^3)^2*M^2)) ≤ T^99972 := by
  have hp := s.tall
  have ht : 1 ≤ T := by linarith
  have hm := s.close
  have hj := s.small
  refine le_trans (b:=(T^3)^6*((T^12612)^5*T^1500*T^2*(T*(T^3)^2*(T^12612)^2))) ?_ ?_
  · gcongr
    linarith
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_succ',←pow_add,←pow_add,
    ←pow_add,←pow_add,←pow_add]
  exact pow_le_pow_right₀ ht (by decide)

lemma Slope.total (s : Slope M J₀ n B T) :
    blockCost M J₀ n B T (T^99930) (T^72) (T^3) ≤ T^99973 := by
  rw [blockCost,mul_add]
  exact tSum ((show (2:ℝ) ≤ 16 by norm_num).trans s.tall) s.good s.bad

end
end Linnik2.Rill

end

/- ValeEpoch -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
structure Epoch (X : ℕ) (T B : ℝ) : Prop where
  start : 2 ≤ X
  wall : T^100000 = X
  tall : 16 ≤ T
  tur : Turan B
  above : B+1 ≤ T
  logcap : log X ≤ T/8
  budget : Skew.Budget X T

lemma epoch (B : ℝ) (hb : Turan B) :
    ∀ᶠ X : ℕ in atTop, Epoch X ((X:ℝ)^(0.00001:ℝ)) B := by
  obtain ⟨C,hC,h⟩ := Skew.budget_exists 0.000005 (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00001)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hv := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.000005)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := (isLittleO_log_rpow_atTop (r:=0.00001) (by norm_num)).bound
    (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop 16),
    ht.eventually (eventually_ge_atTop (B+1)),hv.eventually (eventually_ge_atTop C),
    tendsto_natCast_atTop_atTop.eventually hl] with X hx ha hu hv hl
  have h0 : 0 < (X:ℝ) := by positivity
  have hk := h X hx
  have hh : C*(X:ℝ)^(0.000005:ℝ) ≤ (X:ℝ)^(0.00001:ℝ) :=
    (mul_le_mul_of_nonneg_right (show C ≤ (X:ℝ)^(0.000005:ℝ) from hv)
      (by positivity : 0 ≤ (X:ℝ)^(0.000005:ℝ))).trans_eq
        (by rw [←rpow_add h0, show (0.000005:ℝ)+0.000005=0.00001 by norm_num])
  refine ⟨hx,?_,ha,hb,hu,?_,hk.one.trans hh,fun n hn => (hk.div n hn).trans hh,
    hk.harmonic.trans hh⟩
  · rw [←rpow_mul_natCast h0.le,
      show (0.00001:ℝ)*(↑(100000:ℕ):ℝ) = 1 by norm_num,rpow_one]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg h0.le _)] at hl
  exact (le_abs_self _).trans (hl.trans_eq (by ring))

end
end Linnik2.Rill

end

/- ValeBounds -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
variable (e : Epoch X T B)
include e

lemma Epoch.large : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 16).trans e.tall

lemma Epoch.tiny {d i : ℕ} (hd : (d:ℝ) ≤ T^i) (hi : i ≤ 100000) :
    d ≤ X := Nat.cast_le (α:=ℝ) |>.mp (hd.trans ((pow_le_pow_right₀ e.large hi).trans_eq e.wall))

lemma Epoch.logarithm (hd : 1 ≤ d) (hl : d ≤ X) : largo d ≤ T := by
  have h := log_le_log (by positivity : (0:ℝ)<d) (Nat.cast_le (α:=ℝ) |>.mpr hl)
  unfold largo
  linarith [e.tall,e.logcap]

lemma Epoch.binary : ((Nat.log 2 X+1:ℕ):ℝ) ≤ T := by
  have hx := e.start
  have hx' := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have h := log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 X))
    (show (2:ℝ)^(Nat.log 2 X) ≤ X by exact_mod_cast hx')
  rw [Real.log_pow] at h
  push_cast
  linarith [e.tall,e.logcap,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X))]

lemma Epoch.ceiling :
    T^1499 ≤ (⌊T^1500⌋₊:ℝ) := by
  have ht : 1 ≤ T^1499 := one_le_pow₀ e.large
  have h (u v : ℝ) (ha : 1 ≤ u) (hb : u*16 ≤ v) : u ≤ (⌊v⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one v]
  have hs : T^1499*16 ≤ T^1500 := (mul_le_mul_of_nonneg_left e.tall
    (zero_le_one.trans ht)).trans_eq (pow_succ T 1499).symm
  exact h _ _ ht hs

lemma Epoch.small : (⌊T^1500⌋₊:ℝ) ≤ T^1500 :=
  Nat.floor_le (pow_nonneg (zero_le_one.trans e.large) _)

lemma Epoch.slope (hm : 1 ≤ M) (ha : (M:ℝ) ≤ T^12612) :
    Slope M ⌊T^1500⌋₊ (Nat.log 2 X+1) B T := by
  have hz := (one_le_pow₀ e.large).trans e.ceiling
  have hj : 1 ≤ ⌊T^1500⌋₊ := by exact_mod_cast hz
  refine ⟨e.tall,hm,ha,hj,e.small,zero_le_one.trans e.tur.1,e.above,e.binary,
    e.logarithm (Nat.one_le_pow _ _ hm) ?_,e.logarithm hm (e.tiny ha (by decide)),
    e.logarithm hj (e.tiny e.small (by decide))⟩
  apply e.tiny (i:=12612*6) _ (by decide)
  rw [Nat.cast_pow,pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha _

end
end Linnik2.Rill

end

/- ValeReservoir -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
variable (e : Epoch X T B)
include e

lemma Epoch.boxed (hd : (d:ℝ) ≤ T^200000) (hp : 1 ≤ d) :
    (d.divisors.card:ℝ) ≤ T := by
  apply e.budget.div
  refine mem_Icc.mpr ⟨hp,?_⟩
  have he : T^200000 = (X:ℝ)^2 := by rw [←e.wall,←pow_mul]
  exact_mod_cast hd.trans_eq he

lemma Epoch.reservoir (ha : (M:ℝ) ≤ T^12612) : Reservoir M 6 T := by
  refine ⟨e.large,?_⟩
  intro d hd
  apply e.boxed _ (mem_Icc.mp hd).1
  have h0 := zero_le_one.trans e.large
  have h₁ : (M:ℝ)^6 ≤ T^151345 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 6).trans
      ((pow_mul T 12612 6).symm.le.trans (pow_le_pow_right₀ e.large (by decide)))
  have h₂ : (12:ℝ)*M^12 ≤ T^151345 := by
    have ht : (12:ℝ) ≤ T := (by norm_num : (12:ℝ) ≤ 16).trans e.tall
    refine (mul_le_mul ht (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 12) (by positivity) h0).trans_eq ?_
    rw [←pow_mul,←pow_succ']
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr (mem_Icc.mp hd).2) ?_
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.reduceMul]
  exact (tSum (show 2 ≤ T from (by norm_num : (2:ℝ) ≤ 16).trans e.tall)
    h₁ h₂).trans (pow_le_pow_right₀ e.large (by decide))

lemma Epoch.paid (ha : (M:ℝ) ≤ T^12612)
    {s : ℤ} (hs : s ≠ 0) (hl : |(s:ℝ)| ≤ T^100010)
    (hd : d ∈ Icc 1 (M*⌊T^1500⌋₊)) :
    ((d*s.natAbs).divisors.card:ℝ) ≤ T := by
  apply e.boxed _ (Nat.mul_pos (mem_Icc.mp hd).1 (Int.natAbs_pos.mpr hs))
  rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  have h₁ : (d:ℝ) ≤ T^12612*T^1500 := by
    refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr (mem_Icc.mp hd).2) ?_
    rw [Nat.cast_mul]
    exact mul_le_mul ha e.small (by positivity) (pow_nonneg (zero_le_one.trans e.large) _)
  refine (mul_le_mul h₁ hl (abs_nonneg _) ((Nat.cast_nonneg d).trans h₁)).trans ?_
  rw [←pow_add,←pow_add]
  exact pow_le_pow_right₀ e.large (by decide)

end
end Linnik2.Rill

end

/- ValeBatch -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
variable (e : Epoch X T B)
include e

lemma Epoch.batch (hm : 1 ≤ M) (ha : (M:ℝ) ≤ T^12612)
    (hA : 0 < A) (hper : ∀ d ∈ Icc 1 (M^8), d ∣ A) :
    Batch M ⌊T^1500⌋₊ (Nat.log 2 X+1) A B (T^99930) (T^72) := by
  have h := e.slope hm ha
  have ht := e.large
  refine ⟨⟨?_,by positivity,h.one,by positivity⟩,e.tur,
    (e.tiny ha (by decide)).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X),hA,hper⟩
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 8).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left e.ceiling (by positivity : 0 ≤ T^99930)))
  rw [←pow_mul,←pow_add]
  exact pow_le_pow_right₀ ht (by decide)

lemma Epoch.board (hm : 1 ≤ M) (ha : (M:ℝ) ≤ T^12612)
    (hA : 0 < A) (hper : ∀ d ∈ Icc 1 (M^8), d ∣ A)
    (hx : |(x:ℝ)-a₀| ≤ T^100002) (hy : |(↑(x+N:ℤ):ℝ)-a₀| ≤ T^100002)
    (hI : Fintype.card I = 6) (hij : i₁ ≠ i₂)
    (hs : a₁ i₁ = a₁ i₂) (hd : a₀ ≠ a₁ i₁)
    (hl : |((a₀-a₁ i₁:ℤ):ℝ)| ≤ T^100010) :
    Board M ⌊T^1500⌋₊ (Nat.log 2 X+1) A N x B T (T^99930) (T^72) (T^3)
      a₁ a₀ i₁ i₂ := by
  have ht := e.large
  refine ⟨e.batch hm ha hA hper,e.reservoir ha,?_,?_,hI,hij,hs,hd,
    fun _ hu => e.paid ha (sub_ne_zero.mpr hd) hl hu,by positivity⟩
  · rw [←pow_add]
    exact hx
  rw [←pow_add]
  exact hy

end
end Linnik2.Rill

end

/- ValeTwins -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
variable {i : I}

def pairField (W : ℕ) (w : ℤ) (a₁ : I → ℤ) (P : Finset ℕ)
    (f : I → ℕ → ℝ) (y : ℤ) :=
  ap W w y * ∏ j, (net P (f j) (a₁ j) y)^2

lemma duplicates (i : I) (hI : Fintype.card I = 4) :
    Fintype.card (↥(univ.erase i) × Bool) = 6 := by
  simp [Fintype.card_prod,hI]

lemma splitField (i : I) (W : ℕ) (w : ℤ) (a₁ : I → ℤ) (P : Finset ℕ)
    (f : I → ℕ → ℝ) :
    pairField W w a₁ P f =
      run W w (fun j : ↥(univ.erase i) × Bool => a₁ j.1.val) P (fun j => f j.1.val) *
        (net P (f i) (a₁ i) * net P (f i) (a₁ i)) := by
  funext y
  rw [pairField,←prod_erase_mul _ _ (mem_univ i)]
  simp only [Pi.mul_apply,run,Fintype.prod_prod_type,Fintype.prod_bool,sq]
  rw [←prod_attach (univ.erase i) (fun j => net P (f j) (a₁ j) y * net P (f j) (a₁ j) y)]
  rw [mul_assoc]
  rfl

structure Area (N W : ℕ) (T : ℝ) (x : ℤ) (a₁ : I → ℤ) : Prop where
  wheel : 0 < W
  few : (W:ℝ) ≤ T
  four : Fintype.card I = 4
  apart : ∃ i j, a₁ i ≠ a₁ j
  start : ∀ i, |(x:ℝ)-a₁ i| ≤ T^100002
  finish : ∀ i, |(↑(x+N:ℤ):ℝ)-a₁ i| ≤ T^100002
  span : ∀ i j, |((a₁ i-a₁ j:ℤ):ℝ)| ≤ T^100010

theorem Epoch.four (e : Epoch X T B) (r : Area N W T x a₁)
    (hm : 1 ≤ m) (hl : (m:ℝ) ≤ T^12611)
    (hA : 0 < A) (hper : ∀ d ∈ Icc 1 ((W*m)^8), d ∣ A)
    (w : ℤ) (hp : Clean P m) {F₀ : I → ℕ → ℝ}
    (hc : ∀ i, ∀ d ∈ P, |F₀ i d| ≤ T^3) :
    |delta x N A (pairField W w a₁ P F₀)| ≤ T^99973 := by
  have ht := e.large
  have hw := r.wheel
  have he : m ≤ W*m := Nat.le_mul_of_pos_left m hw
  have hM := hm.trans he
  have hu : (↑(W*m):ℝ) ≤ T^12612 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul r.few hl (Nat.cast_nonneg _) (zero_le_one.trans ht)).trans_eq
      (pow_succ' T 12611).symm
  have hq : Clean P (W*m) := ⟨hp.1.trans (Icc_subset_Icc_right he),hp.2⟩
  have hw' : W*m^6 ≤ (W*m)^6 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 6 ≠ 0) W)
  obtain ⟨i,j,hij⟩ := r.apart
  let u : ↥(univ.erase i) := ⟨j,mem_erase.mpr
    ⟨fun h => hij (congrArg a₁ h.symm),mem_univ _⟩⟩
  let c (p : ↥(univ.erase i) × Bool) := a₁ p.1.val
  have b := e.board (a₁:=c) (i₁:=(u,true)) (i₂:=(u,false)) hM hu hA hper
    (r.start i) (r.finish i) (duplicates i r.four) (by simp) rfl hij (r.span i j)
  rw [splitField i]
  exact (b.eight hw he hw' w hp.1 hq hq (fun p => hc p.1.val)
    (hc i) (hc i)).trans (e.slope hM hu).total

end
end Linnik2.Rill

end

/- FlumeHigh -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
lemma tau1 (hn : 1 ≤ n) : 1 ≤ tau n := by
  have he : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have h : 1 ≤ n.divisors.card := card_pos.mpr ⟨1,he⟩
  unfold tau
  exact_mod_cast h

lemma clear_cost (hy : y ≤ X) (hc : Skew.Band.mass X ≤ 2*log X) (hn : 1 ≤ n) :
    |clear B y n| ≤ tau n*(2*(1+log X)) := by
  have hs : cleanSet B y ⊆ Icc 1 X := (filter_subset _ _).trans (Icc_subset_Icc_right hy)
  have he := pulse_abs (n:=(n:ℤ)) hs (f:=fun _ => 1)
    (fun _ _ => by norm_num) (by positivity)
  rw [Int.natAbs_natCast] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hc.trans (by linarith)) (tau_nonneg n))

lemma high_envelope {a b t L : ℝ} (ht : 1 ≤ t) (hl : 1 ≤ L)
    (ha : |a| ≤ t*(2*L)) (hb : 1 ≤ b) :
    |a^2/b-1|^4 ≤ t^8 * (5^4 * L^8) := by
  have hh : a^2/b ≤ (t*(2*L))^2 :=
    (div_le_self (sq_nonneg _) hb).trans ((sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) ha _))
  have hd : |a^2/b-1| ≤ 5*t^2*L^2 := by
    have h0 : 1 ≤ t^2*L^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (one_le_pow₀ hl)
    rw [abs_le]
    constructor <;> linarith only [hh,h0,div_nonneg (sq_nonneg a) (zero_le_one.trans hb)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hd 4).trans_eq (by ring)


end
end Linnik2.Cubes.Words

end

/- FlumeSlice -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable [NeZero N]

def locus (B r : ℕ) (x : ZMod N) := r+wheel B*x.val

lemma locus_mem (hr : 0 < r) (hr' : r < wheel B) (x : ZMod N) :
    locus B r x ∈ Icc 1 (wheel B*N) := by
  have he := Nat.mul_le_mul_left (wheel B) (Nat.succ_le_of_lt x.val_lt)
  rw [Nat.mul_succ] at he
  rw [mem_Icc,locus]
  omega

lemma locus_inj (hr : r < wheel B) : Injective (locus (N:=N) B r) := by
  intro i j he
  exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_left (by omega : 0 < wheel B)
    (Nat.add_left_cancel he))

lemma steep_high (hr : 0 < r) (hr' : r < wheel B) (hy : 1 < y) (hX : y ≤ wheel B*N)
    (hc : Skew.Band.mass (↑(wheel B*N:ℕ):ℝ) ≤ 2*log (↑(wheel B*N:ℕ):ℝ)) (x : ZMod N) :
    |steep B y r x-1|^4 ≤ tau (locus B r x)^8 * (5^4 * (1+log (↑(wheel B*N:ℕ):ℝ))^8) := by
  have hl := (mem_Icc.mp (locus_mem hr hr' x)).1
  rw [steep_eq]
  apply high_envelope (tau1 hl) (le_add_of_nonneg_right (log_natCast_nonneg _))
    (clear_cost hX hc hl)
  rw [←mass_id]
  exact mass_lower (band B y).law ((band B y).prepare hy).zero


end
end Linnik2.Cubes.Words

end

/- FlumeMass -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable [NeZero N]

def spike (B N : ℕ) :=
  (wheel B:ℝ) * (5^4 * (1+log (↑(wheel B*N:ℕ):ℝ))^264)

lemma spike_nn (B N : ℕ) : 0 ≤ spike B N := by unfold spike; positivity

theorem spike_bound (hr : 0 < r) (hr' : r < wheel B) (hy : 1 < y) (hX : y ≤ wheel B*N)
    (hc : Skew.Band.mass (↑(wheel B*N:ℕ):ℝ) ≤ 2*log (↑(wheel B*N:ℕ):ℝ)) :
    (𝔼 x : ZMod N, |steep B y r x-1|^4) ≤ spike B N := by
  let X := wheel B*N
  have hn := NeZero.pos N
  have h : (∑ x : ZMod N, tau (locus B r x)^8) ≤ (X:ℝ)*(1+log X)^256 := by
    refine le_trans ?_ (moment X 8)
    refine sum_le_sum_of_injOn (locus B r) (locus_inj hr').injOn ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => by positivity)
    intro n he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact locus_mem hr hr' x
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,div_le_iff₀ (by positivity)]
  refine (sum_le_sum (fun x _ => steep_high hr hr' hy hX hc x)).trans ?_
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  change (↑(wheel B*N:ℕ):ℝ) * (1+log X)^256 * (5^4*(1+log X)^8) =
    ((wheel B:ℝ) * (5^4*(1+log X)^264))*N
  rw [Nat.cast_mul]
  generalize (1+log X)=L
  ring


end
end Linnik2.Cubes.Words

end

/- FlumeFlat -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable [NeZero N] [Nonempty I]

omit [DecidableEq I] in
lemma flat_general (Y : I → ZMod N) (hi : Fintype.card I = 4)
    (hh : ¬ ∃ i j, Y i ≠ Y j) (f : ZMod N → ℝ) :
    |Sieve.centered Y f| ≤ 𝔼 x, |f x-1|^4 := by
  let i₀ := Classical.arbitrary I
  push Not at hh
  have he (x : ZMod N) : |∏ i, (f (x-Y i)-1)| = |f (x-Y i₀)-1|^4 := by
    rw [abs_prod]
    have hu : (fun i => |f (x-Y i)-1|) = fun _ : I => |f (x-Y i₀)-1| :=
      funext fun i => by rw [hh i i₀]
    rw [hu,prod_const,card_univ,hi]
  unfold Sieve.centered
  refine (abs_expect_le _ _).trans ?_
  simp_rw [he]
  exact (Fintype.expect_equiv (Equiv.subRight (Y i₀))
    (fun x => |f (x-Y i₀)-1|^4) (fun x => |f x-1|^4) (fun _ => rfl)).le

omit [DecidableEq I] in
theorem flat (Y : I → ZMod N) (hi : Fintype.card I = 4)
    (hh : ¬ ∃ i j, Y i ≠ Y j)
    (hr : 0 < r) (hr' : r < wheel B) (hy : 1 < y) (hX : y ≤ wheel B*N)
    (hc : Skew.Band.mass (↑(wheel B*N:ℕ):ℝ) ≤ 2*log (↑(wheel B*N:ℕ):ℝ)) :
    |Sieve.centered Y (steep B y r)| ≤ spike B N := by
  exact (flat_general Y hi hh _).trans (spike_bound hr hr' hy hX hc)


end
end Linnik2.Cubes.Words

end

/- FlumeRare -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
lemma site_zero {g : (I → Fin M) → ℤ} {w b : ℤ}
    {a : I → ℕ} {P : Finset ℕ} (hs : Mixed.Site B P g w b a)
    (hb : 0 < B) (hm : 0 < M) :
    (univ.filter fun l => g l = 0).card ≤ (Fintype.card I).factorial^2 := by
  let l₀ : I → Fin M := fun _ => ⟨0,hm⟩
  have h := Mixed.count hb hs.pos univ l₀ (-b).toNat
  rw [card_univ] at h
  refine le_trans (card_le_card ?_) h
  intro l hl
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => False.elim (hi (mem_univ i)),?_⟩
  have t := hs.identity l
  rw [(mem_filter.mp hl).2,mul_zero] at t
  change Mixed.value B a l = _
  omega

variable [NeZero M]

lemma site_zero_mean {g : WordSpace M m → ℤ} {w b : ℤ}
    {a : Fin m → ℕ} {P : Finset ℕ} (hs : Mixed.Site B P g w b a)
    (hb : 0 < B) {C : ℝ} (hc : 0 ≤ C)
    (ht : (m.factorial:ℝ)^2 * C ≤ (M:ℝ)^m*ε) :
    (𝔼 l, if g l = 0 then C else 0) ≤ ε := by
  have hm := NeZero.pos M
  unfold WordSpace at *
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,div_le_iff₀' (by positivity),←sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by
    have h := site_zero hs hb hm
    rw [Fintype.card_fin] at h
    exact_mod_cast h) hc).trans ht


end
end Linnik2.Cubes.Words

end

/- FlumeEvent -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable [NeZero N] [NeZero M]

def chargePoint (p q : I) (Y : I → ZMod N) (C : ℝ) :=
  if Shell.diff Y (fun _ => false) (p,q) = 0 then C else 0

omit [NeZero N] [Fintype I] in
lemma charge_nn (p q : I) (Y : I → ZMod N) {C : ℝ} (hc : 0 ≤ C) :
    0 ≤ chargePoint p q Y C := by
  unfold chargePoint
  split <;> simp [hc]

omit [NeZero N] [Fintype I] in
lemma charge_eq {p q : I} (hp : p ≠ q) {Y : I → ZMod N} (hh : ¬∃ i j, Y i ≠ Y j)
    (C : ℝ) : chargePoint p q Y C = C := by
  push Not at hh
  simp [chargePoint,Shell.diff,hp,shiftVal,hh p q]

lemma Frame.charge (h : Frame S B N A) (hb : 0 < B)
    (v : I → WordSpace M m) {p q : Vertex I} (hp : p ≠ q)
    {C : ℝ} (hc : 0 ≤ C) (ht : (m.factorial:ℝ)^2 * C ≤ (M:ℝ)^m*ε) :
    (𝔼 u, chargePoint p q (vertex (shifts N A) u v) C) ≤ ε := by
  obtain ⟨i,hi⟩ := index p q hp
  rw [GridCS.resample i]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=I → WordSpace M m)) ε]
  refine expect_le_expect fun z _ => ?_
  obtain ⟨w,b,a,g⟩ := Frame.slice z v (fun _ => false) h hp hi
  exact site_zero_mean g hb hc ht


end
end Linnik2.Cubes.Words

end

/- ValePulse -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open GBLin.ShiftSel GBLin.ShiftDisp Skew.UnitHeight
variable {P₀ : Finset ℕ}
def sheet (m : ℕ) := (Icc 1 m).filter Squarefree

lemma clean_sheet (m : ℕ) : Clean (sheet m) m :=
  ⟨filter_subset _ _,fun _ hd => (mem_filter.mp hd).2⟩

def entry (P : Finset ℕ) (m : ℕ) := coef (pack (m+1) P (fun _ => 1)) (m+1)

lemma pulse_net (hm : 1 ≤ m) (hp : P ⊆ Icc 1 m) (z y : ℤ) :
    pulse P (fun _ => 1) (y-z) = net (sheet m) (entry P m) z y := by
  have hu : P ⊆ Ico 1 (m+1) := by
    intro d hd
    obtain ⟨h,h'⟩ := mem_Icc.mp (hp hd)
    exact mem_Ico.mpr ⟨h,Nat.lt_succ_of_le h'⟩
  have hh : 2 ≤ m+1 := by omega
  rw [←pack_sum hh hu,bsum_series _ hh (pack_zero _ _ _),series,net,entry]
  have hs := (clean_sheet m).1.trans (Icc_subset_Icc_right (Nat.le_succ _))
  rw [←sum_subset hs (f:=fun d : ℕ => if (d:ℤ) ∣ y-z then
    coef (pack (m+1) P (fun _ => 1)) (m+1) d else 0) ?_]
  · refine sum_congr rfl fun d _ => ?_
    by_cases hd : (d:ℤ) ∣ y-z <;> simp [ap,hd]
  intro d hd he
  have hl := (mem_Icc.mp hd).1
  by_cases ha : d ≤ m
  · have hq : ¬Squarefree d := fun h => he (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,ha⟩,h⟩)
    simp [coef_of_not_squarefree _ _ hq]
  simp [coef_of_large hh (pack_zero _ _ _) (show m+1 ≤ d by omega)]

lemma smaller (h : Skew.Budget X T) (hm : m ≤ X) : Skew.Budget m T := by
  refine ⟨h.one,fun d hd => h.div d (Icc_subset_Icc_right
    (Nat.pow_le_pow_left hm 2) hd),le_trans ?_ h.harmonic⟩
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hm) fun _ _ _ => by positivity

lemma entry_bound (h : Skew.Budget X T) (hm : m+1 ≤ X) (hd : d ∈ sheet m) :
    |entry P m d| ≤ T^3 := by
  apply (smaller h hm).coefficient _ (Icc_subset_Icc_right
    (Nat.le_succ _) ((clean_sheet m).1 hd))
  intro z
  unfold pack
  split <;> norm_num

end
end Linnik2.Rill

end

/- ValePair -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open GBLin.ShiftSel GBLin.ShiftDisp Skew.UnitHeight
variable {P₀ : Finset ℕ}
def flipEntry (P : Finset ℕ) (m : ℕ) (b : Bool) (d : ℕ) : ℝ :=
  if b then entry P m d else if d=1 then 1 else 0

def pick (C : ℝ) (b : Bool) : ℝ := if b then 1/C else -1

def projected (P : Finset ℕ) (C : ℝ) (n : ℤ) :=
  pulse P (fun _ => 1) n ^ 2 / C - 1

lemma sheet_unit (hm : 1 ≤ m) : 1 ∈ sheet m :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hm⟩,squarefree_one⟩

lemma flip_unit (P : Finset ℕ) (hm : 1 ≤ m) (z y : ℤ) :
    net (sheet m) (flipEntry P m false) z y = 1 := by
  rw [net,sum_eq_single_of_mem 1 (sheet_unit hm)]
  · simp [flipEntry,ap]
  intro d _ hd
  simp [flipEntry,hd]

lemma projected_net (hm : 1 ≤ m) (hp : P ⊆ Icc 1 m) (C : ℝ) (z y : ℤ) :
    projected P C (y-z) =
      ∑ b, pick C b * (net (sheet m) (flipEntry P m b) z y)^2 := by
  rw [projected,pulse_net hm hp,Fintype.sum_bool,flip_unit P hm]
  simp only [pick,show flipEntry P m true = entry P m from rfl,↓reduceIte,Bool.false_eq_true]
  ring

lemma flip_price (h : Skew.Budget X T) (hm : m+1 ≤ X)
    (P : Finset ℕ) (b : Bool) (hd : d ∈ sheet m) : |flipEntry P m b d| ≤ T^3 := by
  unfold flipEntry
  have hu := one_le_pow₀ h.one (n:=3)
  split
  · exact entry_bound h hm hd
  split <;> simp only [abs_one,abs_zero] <;> linarith

lemma pick_small {C : ℝ} (hc : 1 ≤ C) (u : I → Bool) : |∏ i, pick C (u i)| ≤ 1 := by
  rw [abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  unfold pick
  split
  · rw [abs_div,abs_one,abs_of_pos (zero_lt_one.trans_le hc)]
    exact div_le_one_of_le₀ hc (zero_le_one.trans hc)
  norm_num

end
end Linnik2.Rill

end

/- ValeField -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open GBLin.ShiftSel GBLin.ShiftDisp Skew.UnitHeight
variable {P₀ : Finset ℕ}
def field (W : ℕ) (w : ℤ) (a₁ : I → ℤ) (P : Finset ℕ) (C : ℝ) (y : ℤ) :=
  ap W w y * ∏ i, projected P C (y-a₁ i)

lemma unfold_field (hm : 1 ≤ m) (hp : P ⊆ Icc 1 m) (W : ℕ) (w : ℤ)
    (a₁ : I → ℤ) (C : ℝ) :
    field W w a₁ P C = fun y => ∑ u : I → Bool, (∏ i, pick C (u i)) *
      pairField W w a₁ (sheet m) (fun i => flipEntry P m (u i)) y := by
  funext y
  simp only [field,projected_net hm hp]
  rw [Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_mul_distrib,pairField,mul_left_comm]

theorem Epoch.center (e : Epoch X T B) (r : Area N W T x a₁)
    (hm : 1 ≤ m) (hl : (m:ℝ) ≤ T^12611) (hy : m+1 ≤ X)
    (hA : 0 < A) (hper : ∀ d ∈ Icc 1 ((W*m)^8), d ∣ A)
    (w : ℤ) (hp : P ⊆ Icc 1 m) {C : ℝ} (hc : 1 ≤ C) :
    |delta x N A (field W w a₁ P C)| ≤ T^99974 := by
  rw [unfold_field hm hp,linear]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _u : I → Bool, T^99973 := by
      refine sum_le_sum fun u _ => ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (pick_small hc u)).trans ?_
      exact e.four r hm hl hA hper w (clean_sheet m) (fun i _ hd =>
        flip_price e.budget hy P (u i) hd)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,r.four,Fintype.card_bool]
      have ht := e.tall
      exact (mul_le_mul_of_nonneg_right (by norm_num; exact ht : ((2:ℕ)^4:ℕ) ≤ T)
        (pow_nonneg (zero_le_one.trans e.large) _)).trans_eq (pow_succ' T 99973).symm

end
end Linnik2.Rill

end

/- FordCRT -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable {Q : Type*} [Fintype Q] [DecidableEq Q] {q₁ : Q → ℕ} [∀ p, NeZero (q₁ p)]

theorem complete (h : Pairwise fun i j => (q₁ i).Coprime (q₁ j))
    (G : (∀ p, ZMod (q₁ p)) → ℝ) (F : ℤ → ℝ)
    (hF : ∀ x : ℤ, F x = G (fun p => (x : ZMod (q₁ p)))) [NeZero V] :
    Ram.avg ((∏ p, q₁ p)*V) F = 𝔼 z, G z := by
  let m := ∏ p, q₁ p
  let : NeZero m := ⟨(prod_pos fun p _ => NeZero.pos (q₁ p)).ne'⟩
  let e := ZMod.prodEquivPi q₁ h
  have he (x : ℤ) : e (x : ZMod m) = fun p => (x : ZMod (q₁ p)) := by
    rw [map_intCast]
    rfl
  have hc : Ram.Cycle m F := by
    intro x y hxy
    rw [hF,hF,←he,←he,hxy]
  rw [Ram.avg_extend hc]
  have hmean : Ram.avg m F = 𝔼 x : ZMod m, F x.val := by
    rw [Ram.avg_residue,expect_eq_sum_div_card,card_univ,ZMod.card]
  rw [hmean]
  refine Fintype.expect_equiv e.toEquiv _ _ fun x => ?_
  rw [hF,←he,Int.cast_natCast,ZMod.natCast_zmod_val]
  rfl

end
end Linnik2.Rill

end

/- FordStrip -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
lemma ap_window (hr : r < W) {j : ℕ} (hj : j < W) (t : ℤ) :
    ap W r ((W:ℤ)*t + j) = if j=r then 1 else 0 := by
  have h : NeZero W := ⟨by omega⟩
  have e : ((j:ZMod W) = (r:ZMod W)) ↔ j=r := by
    refine ⟨fun hm => ?_,fun hm => congrArg Nat.cast hm⟩
    simpa only [val_natCast_of_lt hj,val_natCast_of_lt hr] using congrArg ZMod.val hm
  simp only [ap,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,ZMod.natCast_self,zero_mul,zero_add,
    sub_eq_zero,e]

lemma strip_reduce (hr : r < W) (F : ℤ → ℝ) (a N : ℕ) :
    strip ((W:ℤ)*a-1) (W*N) (ap W r * F) =
      ∑ j ∈ range N, F (r+(W:ℤ)*(a+j)) := by
  unfold strip
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,add_right_inj]
    have et (j : ℕ) : (W:ℤ)*a-1+↑(W*N+j+1:ℕ) = W*(a+(N:ℤ))+j := by
      push_cast
      ring
    rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
    · rw [Pi.mul_apply,et,ap_window hr hr,ite_eq_left rfl,one_mul,add_comm _ (r:ℤ)]
    intro j hj he
    rw [Pi.mul_apply,et,ap_window hr (mem_range.mp hj),ite_eq_right he,zero_mul]

end
end Linnik2.Rill

end

/- FordSegment -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
lemma strip_delta (hr : r < W) (F : ℤ → ℝ) (a N V : ℕ) :
    delta ((W:ℤ)*a-1) (W*N) (W*V) (ap W r * F) =
      (∑ j ∈ range N, F (r+(W:ℤ)*(a+j))) -
        N*Ram.avg V (fun j => F (r+(W:ℤ)*j)) := by
  have hz : 0 < (W:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := strip_reduce hr F 0 V
  simp only [Nat.cast_zero,mul_zero,zero_sub,zero_add] at h
  rw [delta,strip_reduce hr,h,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ hz.ne',Ram.avg]
  ring

lemma to_segment [NeZero X] (hr : r < W) (F : ℤ → ℝ) (a : ℕ) (hb : b ≤ X) (V : ℕ) :
    (𝔼 j : ZMod X, segment a b j * F (r+(W:ℤ)*j.val)) -
      (↑(b-a:ℕ):ℝ)/X*Ram.avg V (fun j => F (r+(W:ℤ)*j)) =
        delta ((W:ℤ)*a-1) (W*(b-a)) (W*V) (ap W r * F)/X := by
  rw [strip_delta hr,segment_mean hb (fun j => F (r+(W:ℤ)*j))]
  ring

end
end Linnik2.Rill

end

/- FordSite -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
def offsetAt (Y : I → ZMod X) (k₁ : I → Bool) (i : I) : ℤ :=
  (Y i).val - if k₁ i then (X:ℤ) else 0

def coordinates (n m r : ℕ) (Y : I → ZMod X) (k₁ : I → Bool) :=
  (band n m).positions (target n m r) Y k₁

omit [Fintype I] in
lemma coords_cast (p : (band n m).Idx) (i : I) :
    coordinates n m r Y k₁ p i = target n m r p +
      (offsetAt Y k₁ i : ZMod ((band n m).num p)) := by
  simp only [coordinates,Band.positions,points,bump,offsetAt]
  cases k₁ i <;> simp
  abel

lemma reg_hit (p : (band n m).Idx) (t x : ℤ) :
    (x : ZMod ((band n m).num p)) = target n m r p + (t : ZMod ((band n m).num p)) ↔
      ((r+(wheel n:ℤ)*x-(wheel n:ℤ)*t:ℤ):ZMod ((band n m).num p)) = 0 := by
  let q := (band n m).num p
  have hc : Nat.Coprime (wheel n) q :=
    (((band n m).prime p).coprime_iff_not_dvd.mpr (factor_clear p)).symm
  have h := ZMod.coe_mul_inv_eq_one _ hc
  rw [←sub_eq_iff_eq_add,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,add_sub_assoc,←mul_sub]
  change (x:ZMod q)-t = (wheel n:ZMod q)⁻¹ * -r ↔ _
  constructor
  · intro e
    rw [e,←mul_assoc,h,one_mul,add_neg_cancel]
  intro e
  have a := eq_neg_of_add_eq_zero_right e
  rw [←a,←mul_assoc,mul_comm _ (wheel n : ZMod q),h,one_mul]

end
end Linnik2.Rill

end

/- FordWide -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
open Skew.UnitHeight Skew.Band.Mean
omit [Fintype I] in
lemma reg_col (p : (band n m).Idx) (i : I) (x : ℤ) :
    col ((band n m).muler p) (coordinates n m r Y k₁ p i)
      (x : ZMod ((band n m).num p)) =
    Ram.c ((band n m).num p) (r+(wheel n:ℤ)*x-wheel n*offsetAt Y k₁ i) := by
  rw [Ram.c_val ((band n m).prime p),coords_cast]
  simp only [←reg_hit]
  split
  · next e => rw [e,col_hit ((band n m).law.form p)]
  · next e => rw [col_off _ e,symbol_off]

omit [Fintype I] in
lemma reg_basis (D₀ : Finset (band n m).Idx) (i : I) (x : ℤ) :
    basis (band n m).muler (oneSite (coordinates n m r Y k₁) i)
      (fun _ => (x : ZMod _)) D₀ =
    wave (modOf (band n m) D₀) (r+(wheel n:ℤ)*x-wheel n*offsetAt Y k₁ i) := by
  rw [basis,clean_chi (modOf_free _ _),Ram.chi,prime_factors,
    prod_image (show Set.InjOn (band n m).num D₀ from fun _ _ _ _ e => Subtype.ext e)]
  exact prod_congr rfl fun p _ => reg_col p i x

omit [Fintype I] in
lemma reg_center (i : I) (x : ℤ) :
    Shell.centered (band n m).muler (divisors (band n m).num m)
      (oneSite (coordinates n m r Y k₁) i) (fun _ => (x : ZMod _)) =
    projected (cleanSet n m) (TZPS.sqfHarmonic (wheel n) m)
      (r+(wheel n:ℤ)*x-wheel n*offsetAt Y k₁ i) := by
  rw [Shell.centered,mass_id,poly,projected,pulse,←image_mod,sum_image (modOf_inj _).injOn]
  simp only [one_mul,reg_basis]

end
end Linnik2.Rill

end

/- FordGlobal -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
def affineOffset (W : ℕ) (Y : I → ZMod X) (k₁ : I → Bool) (i : I) :=
  (W:ℤ)*offsetAt Y k₁ i

def onWheel (n m : ℕ) (Y : I → ZMod X) (k₁ : I → Bool) (y : ℤ) :=
  ∏ i, projected (cleanSet n m) (TZPS.sqfHarmonic (wheel n) m)
    (y-affineOffset (wheel n) Y k₁ i)

def onSites (n m r : ℕ) (Y : I → ZMod X) (k₁ : I → Bool) (v : (band n m).Space) :=
  ∏ i, Shell.centered (band n m).muler (divisors (band n m).num m)
    (oneSite (coordinates n m r Y k₁) i) v

lemma compare_integrand (x : ℤ) :
    onWheel n m Y k₁ (r+(wheel n:ℤ)*x) =
      onSites n m r Y k₁ (fun _ => (x:ZMod _)) :=
  prod_congr rfl fun i _ => (reg_center i x).symm

def fullPeriod (n m : ℕ) := (∏ p, (band n m).num p)*((wheel n*m)^8).factorial

lemma complete_wheel (Y : I → ZMod X) (k₁ : I → Bool) (n m r : ℕ) :
    Ram.avg (fullPeriod n m) (fun x => onWheel n m Y k₁ (r+(wheel n:ℤ)*x)) =
      𝔼 v, onSites n m r Y k₁ v := by
  let : NeZero ((wheel n*m)^8).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  exact complete (V:=((wheel n*m)^8).factorial) (band n m).pair
    (onSites n m r Y k₁) (fun x => onWheel n m Y k₁ (r+(wheel n:ℤ)*x))
    (fun x => compare_integrand (Y:=Y) (k₁:=k₁) (n:=n) (m:=m) (r:=r) x)

lemma full_pos (n m : ℕ) : 0 < fullPeriod n m :=
  Nat.mul_pos (prod_pos fun _ _ => NeZero.pos _) (Nat.factorial_pos _)

lemma full_div (hd : d ∈ Icc 1 ((wheel n*m)^8)) :
    d ∣ wheel n*fullPeriod n m :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) _) _

end
end Linnik2.Rill

end

/- FordAxis -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X]

omit [Fintype I] in
lemma affine_max (i : I) :
    |(affineOffset W Y k₁ i:ℝ)| ≤ W*(X:ℝ) := by
  rw [affineOffset,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hu := ZMod.val_lt (Y i)
  rw [offsetAt]
  cases k₁ i
  · simpa only [Bool.false_eq_true,↓reduceIte,sub_zero,Int.cast_natCast,Nat.abs_cast]
      using (Nat.cast_le (α:=ℝ) |>.mpr hu.le)
  simp only [↓reduceIte,Int.cast_sub,Int.cast_natCast,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (Y i).val,
    Nat.cast_le (α:=ℝ) |>.mpr hu.le,Nat.cast_nonneg (α:=ℝ) X]

omit [Fintype I] in
lemma affine_distinct (hw : 0 < W) (hij : Y i₁ ≠ Y i₂) (k₁ : I → Bool) :
    affineOffset W Y k₁ i₁ ≠ affineOffset W Y k₁ i₂ := by
  intro h
  have he := mul_left_cancel₀ (by positivity : (W:ℤ) ≠ 0) h
  have hc := congrArg (Int.cast : ℤ → ZMod X) he
  have hv (i : I) : (offsetAt Y k₁ i:ZMod X) = Y i := by
    cases hh : k₁ i <;> simp [offsetAt,hh,ZMod.natCast_self]
  rw [hv,hv] at hc
  exact hij hc

omit [NeZero X] in
lemma physical_end (ha : a ≤ X) :
    |(↑((W:ℤ)*a-1):ℝ)| ≤ W*(X:ℝ)+1 := by
  rw [Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  refine (abs_sub _ _).trans ?_
  rw [abs_one,abs_of_nonneg (by positivity : (0:ℝ) ≤ (W:ℝ)*a)]
  gcongr

omit [NeZero X] in
lemma Epoch.horizon (e : Epoch X T B) (hu : (W:ℝ) ≤ T) :
    (W*(X:ℝ)+1)+W*(X:ℝ) ≤ T^100002 := by
  have h : W*(X:ℝ) ≤ T^100001 :=
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans_eq
      (by rw [←e.wall,←pow_succ'])
  have ht : 1 ≤ T^100001 := one_le_pow₀ e.large
  have hs : T^100001 * 16 ≤ T^100002 := (mul_le_mul_of_nonneg_left e.tall
    (zero_le_one.trans ht)).trans_eq (pow_succ T 100001).symm
  linarith only [h,ht,hs]

end
end Linnik2.Rill

end

/- FordArea -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X]

lemma Epoch.area (e : Epoch X T B) (hw : 0 < W) (hu : (W:ℝ) ≤ T)
    (hi : Fintype.card I = 4) (hh : ∃ i j, Y i ≠ Y j) (k₁ : I → Bool)
    (ha : a ≤ b) (hb : b ≤ X) :
    Area (W*(b-a)) W T ((W:ℤ)*a-1) (affineOffset W Y k₁) := by
  have hn := e.horizon hu
  refine ⟨hw,hu,hi,?_,?_,?_,?_⟩
  · obtain ⟨i,j,hij⟩ := hh
    exact ⟨i,j,affine_distinct hw hij k₁⟩
  · exact fun i => (abs_sub _ _).trans
      ((add_le_add (physical_end (ha.trans hb)) (affine_max i)).trans hn)
  · have he : (W:ℤ)*a-1+↑(W*(b-a):ℕ) = (W:ℤ)*b-1 := by
      rw [Nat.cast_mul,Nat.cast_sub ha]
      ring
    rw [he]
    exact fun i => (abs_sub _ _).trans ((add_le_add (physical_end hb) (affine_max i)).trans hn)
  intro i j
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans ((add_le_add ((affine_max i).trans
    (le_add_of_nonneg_right zero_le_one)) (affine_max j)).trans (hn.trans
      (pow_le_pow_right₀ e.large (by decide))))

omit [NeZero X] in
lemma Epoch.room (e : Epoch X T B) (hl : (m:ℝ) ≤ T^12611) : m+1 ≤ X := by
  apply e.tiny (i:=12611+1) _ (by decide)
  rw [Nat.cast_add,Nat.cast_one]
  exact tSum ((by norm_num : (2:ℝ) ≤ 16).trans e.tall) hl (one_le_pow₀ e.large)

end
end Linnik2.Rill

end

/- FordDelta -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X]

theorem Epoch.shifted (e : Epoch X T B) (hW : (wheel n:ℝ) ≤ T)
    (hi : Fintype.card I = 4) (hh : ∃ i j, Y i ≠ Y j) (k₁ : I → Bool)
    (hm : 1 < m) (hl : (m:ℝ) ≤ T^12611) (hr : r < wheel n)
    (ha : a ≤ b) (hb : b ≤ X) :
    |(𝔼 j : ZMod X, segment a b j * onSites n m r Y k₁ (sample (band n m).num j)) -
       (↑(b-a:ℕ):ℝ)/X*(𝔼 v, onSites n m r Y k₁ v)| ≤ T^99974 / X := by
  have hw : 0 < wheel n := by omega
  have h₀ : 1 ≤ TZPS.sqfHarmonic (wheel n) m := by
    rw [←mass_id]
    exact mass_lower (band n m).law ((band n m).prepare hm).zero
  have hsub : cleanSet n m ⊆ Icc 1 m := filter_subset _ _
  have hseg := to_segment (X:=X) hr (onWheel n m Y k₁) a hb (fullPeriod n m)
  rw [complete_wheel] at hseg
  have he (j : ZMod X) : onWheel n m Y k₁ (r+(wheel n:ℤ)*j.val) =
      onSites n m r Y k₁ (sample (band n m).num j) := by
    simp only [compare_integrand,Int.cast_natCast]
    rfl
  simp_rw [he] at hseg
  rw [hseg,abs_div,Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact e.center (e.area hw hW hi hh k₁ ha hb) hm.le hl (e.room hl)
    (Nat.mul_pos hw (full_pos _ _)) (fun _ hd => full_div hd) r hsub h₀

end
end Linnik2.Rill

end

/- FordZone -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X] [DecidableEq I]

lemma neatZone (w : I → ℕ) (k₁ : I → Bool) :
    ∃ a b, a ≤ b ∧ b ≤ X ∧ Sieve.zone (n:=X) w k₁ = segment a b := by
  obtain ⟨a,b,hb,h⟩ := zone_segment (n:=X) w k₁
  refine ⟨min a b,b,min_le_right _ _,hb,h.trans ?_⟩
  funext j
  have hj : (a ≤ j.val ∧ j.val < b) ↔ (min a b ≤ j.val ∧ j.val < b) := by omega
  simp only [Sieve.segment,hj]

lemma join_errors {u v a b t : ℝ} (hu : |u-t*v| ≤ a) (hv : |v| ≤ b)
    (ht : 0 ≤ t) (hs : t ≤ 1) : |u| ≤ a+b := by
  have hw : |t*v| ≤ b := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hv
  have hz := (abs_add_le _ _).trans (add_le_add hu hw)
  rwa [sub_add_cancel] at hz

lemma expect_instances {U : Type} {inst₁ inst₂ : Fintype U} {f : U → ℝ} {C : ℝ}
    (h : |𝔼 x ∈ @Finset.univ U inst₁, f x| ≤ C) :
    |𝔼 x ∈ @Finset.univ U inst₂, f x| ≤ C := by
  cases Subsingleton.elim inst₁ inst₂
  exact h

lemma plain_model [Nonempty I] {K : ℝ} (hk : 1 ≤ K) (S : Band) (k₁ : I → Bool) (Y : I → ZMod X)
    (t : S.Space) (hm : 1 < m)
    (hprod : (∏ p, S.muler p) ≤ K *
      Shell.mass (Rings S.num) S.muler (divisors S.num m)) :
    |𝔼 v, ∏ i, Shell.centered S.muler (divisors S.num m)
      (oneSite (S.positions t Y k₁) i) v| ≤ K^Fintype.card I *
        finePenalty I (Rings S.num) (S.flags (Shell.diff Y k₁)) :=
  expect_instances (flex_model (I:=I) (P:=S.Idx) (Ω:=Rings S.num) (s:=S.positions t Y k₁)
    (D:=divisors S.num m) (c:=S.muler) (d:=S.flags (Shell.diff Y k₁))
    (S.prepare hm).zero S.law (S.collide t Y k₁) hk hprod)

lemma model_bound [Nonempty I] (k₁ : I → Bool) (Y : I → ZMod X) (r : ℕ)
    (hm : 1 < m)
    (hprod : (∏ p, (band n m).muler p) ≤ uniformK *
      Shell.mass (Rings (band n m).num) (band n m).muler (divisors (band n m).num m)) :
    |𝔼 v, onSites n m r Y k₁ v| ≤ uniformK^Fintype.card I *
        finePenalty I (Rings (band n m).num) ((band n m).flags (Shell.diff Y k₁)) := by
  exact plain_model K_one (band n m) k₁ Y (target n m r) hm hprod

theorem Epoch.zone_bound [Nonempty I] (e : Epoch X T B) (hW : (wheel n:ℝ) ≤ T)
    (hi : Fintype.card I = 4) (hh : ∃ i j, Y i ≠ Y j) (k₁ : I → Bool)
    (hm : 1 < m) (hl : (m:ℝ) ≤ T^12611) (hr : r < wheel n)
    (hprod : (∏ p, (band n m).muler p) ≤ uniformK *
      Shell.mass (Rings (band n m).num) (band n m).muler (divisors (band n m).num m)) :
    |𝔼 j : ZMod X, Sieve.zone (fun i => (Y i).val) k₁ j *
      onSites n m r Y k₁ (sample (band n m).num j)| ≤
      T^99974 / X + uniformK^Fintype.card I *
        finePenalty I (Rings (band n m).num) ((band n m).flags (Shell.diff Y k₁)) := by
  obtain ⟨a,b,ha,hb,h⟩ := neatZone (X:=X) (fun i => (Y i).val) k₁
  rw [h]
  have ht := e.shifted hW hi hh k₁ hm hl hr ha hb
  have hf := model_bound k₁ Y r hm hprod
  have hw : (↑(b-a:ℕ):ℝ)/X ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (Nat.sub_le b a).trans hb)
    (Nat.cast_nonneg _)
  exact join_errors ht hf (by positivity) hw

end
end Linnik2.Rill

end

/- FordApart -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {M N H A J₀ n q d a m k r g l W : ℕ} {D B L R T Z : ℝ}
variable {x y z w c a₀ r₀ : ℤ}
variable {P S : Finset ℕ} {f h : ℕ → ℝ}
variable {v : I → ℕ} {a₁ : I → ℤ} {i₁ i₂ : I}

variable {X : ℕ}
open Sieve Sieve.Shell Cubes Cubes.AP Wheel
variable {b H₀ V u r₁ : ℕ} {Y : I → ZMod X} {k₁ : I → Bool}
variable [NeZero X] [DecidableEq I] [Nonempty I]

def feeAt (n m : ℕ) (Y : I → ZMod X) (k₁ : I → Bool) :=
  uniformK^Fintype.card I *
    finePenalty I (Rings (band n m).num) ((band n m).flags (Shell.diff Y k₁))

theorem Epoch.separated (e : Epoch X T B) (hW : (wheel n:ℝ) ≤ T)
    (hi : Fintype.card I = 4) (hh : ∃ i j, Y i ≠ Y j)
    (hm : 1 < m) (hl : (m:ℝ) ≤ T^12611) (hr : r < wheel n)
    (hprod : (∏ p, (band n m).muler p) ≤ uniformK *
      Shell.mass (Rings (band n m).num) (band n m).muler (divisors (band n m).num m)) :
    |Sieve.centered Y (Words.steep n m r)| ≤ ∑ k, (T^99974/X + feeAt n m Y k) := by
  let w (i : I) := (Y i).val
  have j (x : ZMod X) : (∏ i, (Words.steep n m r (x-Y i)-1)) =
      ∑ k, Sieve.zone w k x * onSites n m r Y k (sample (band n m).num x) := by
    simp only [Sieve.zone,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    exact prod_congr rfl fun i _ => (band n m).at_site (target n m r) m x Y (wrap w x) rfl i
  unfold Sieve.centered
  simp_rw [j,partial_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun k _ => e.zone_bound hW hi hh k hm hl hr hprod)

end
end Linnik2.Rill

end

/- FlumeBound -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
structure AtScale (B N y : ℕ) (T E : ℝ) : Prop where
  age : Rill.Epoch N T E
  wheel_small : (wheel B:ℝ) ≤ T
  length : 1 < y
  limit : (y:ℝ) ≤ T^12611
  mass_bound : (∏ p, (band B y).muler p) ≤ uniformK *
    Shell.mass (Rings (band B y).num) (band B y).muler (divisors (band B y).num y)
  denom : Skew.Band.mass (↑(wheel B*N:ℕ):ℝ) ≤ 2*log (↑(wheel B*N:ℕ):ℝ)

omit [NeZero N] in
lemma fee_nonneg (B y : ℕ) (Y : I → ZMod N) (k : I → Bool) :
    0 ≤ Rill.feeAt B y Y k := by
  have hf := friction_pos (Ω:=Rings (band B y).num) I
    (d:=(band B y).flags (Shell.diff Y k))
    (fun _ => sum_nonneg fun _ _ => flag_nn _ _)
  have hk := K_one
  unfold Rill.feeAt finePenalty fineFee
  positivity

theorem AtScale.compare [Nonempty I] (h : AtScale B N y T E)
    (hr : 0 < r) (hr' : r < wheel B) (hi : Fintype.card I = 4)
    {p q : I} (hp : p ≠ q) (Y : I → ZMod N) :
    Sieve.centered Y (steep B y r) ≤ (∑ k, (T^99974/N + Rill.feeAt B y Y k)) +
      chargePoint p q Y (spike B N) := by
  by_cases hh : ∃ i j, Y i ≠ Y j
  · exact le_add_of_le_of_nonneg (le_of_abs_le
      (h.age.separated h.wheel_small hi hh h.length h.limit hr' h.mass_bound))
        (charge_nn p q Y (spike_nn _ _))
  rw [charge_eq hp hh]
  have he : y ≤ wheel B*N :=
    (h.age.tiny h.limit (by decide)).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact le_add_of_nonneg_of_le (sum_nonneg (fun k _ => add_nonneg (by positivity) (fee_nonneg _ _ _ _))) (le_of_abs_le
      (flat Y hi hh hr hr' h.length he h.denom))


end
end Linnik2.Cubes.Words

end

/- FlumeVolume -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
variable [NeZero M]

theorem Frame.volume_four (h : Frame (band n.factorial y) n.factorial N A)
    (e : AtScale n.factorial N y T E) (he : 0 ≤ ε)
    (hb : Safe n.factorial M m (exponent (Vertex I)) (band n.factorial y).support ε)
    (hn : 0 < n) (hd : drift (Vertex I) n ≤ 1) (hd' : drift (Vertex I) n ≤ ε)
    (hi : Fintype.card (Vertex I) = 4) (hr : 0 < r) (hr' : r < wheel n.factorial)
    (ha : T^99974/N ≤ ε)
    (ht : (m.factorial:ℝ)^2 * spike n.factorial N ≤ (M:ℝ)^m * ε) :
    volume (shifts N A) (steep n.factorial y r-1) ≤
      (uniformK^Fintype.card (Vertex I) * budget (Vertex I) + 1) * ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  have : Nontrivial (Vertex I) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p,q,hp⟩ := exists_pair_ne (Vertex I)
  rw [GridCS.expansion,add_mul,one_mul]
  apply le_trans _ (expect_const (univ_nonempty (α:=I → WordSpace M m)) _).le
  refine expect_le_expect fun v _ => ?_
  apply (expect_le_expect (s:=univ) fun u _ =>
    e.compare hr hr' hi hp (vertex (shifts N A) u v)).trans
  rw [expect_add_distrib]
  refine add_le_add ?_ (h.charge (Nat.factorial_pos _) v hp (spike_nn _ _) ht)
  let F := uniformK^Fintype.card (Vertex I)
  have hF : 1 ≤ F := one_le_pow₀ K_one
  rw [partial_sum,budget,mul_left_comm,mul_assoc,←card_univ (α:=Vertex I → Bool),
    ←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun k _ => ?_
  simp only [Rill.feeAt]
  rw [expect_add_distrib,expect_const univ_nonempty,←mul_expect]
  rw [mul_assoc (uniformK^_),add_mul,one_mul,mul_add]
  refine add_le_add (ha.trans (le_mul_of_one_le_left he hF))
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hF))
  apply (expect_le_expect (s:=univ) fun u _ =>
    (band n.factorial y).tariff hn (band_out _ _) hd (delta N A v u k)).trans
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  rw [mul_assoc (bulk _),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hd' (h.loss_avg he hb v k))
    (by unfold bulk; positivity)


end
end Linnik2.Cubes.Words

end

/- FlumeSize -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {M m n N B z y r X : ℕ}
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable {ε : ℝ}
open Linnik2.Skew.Band.Mean
variable {T E : ℝ} [NeZero N]
def spikeK (B : ℕ) :=
  (wheel B:ℝ) * (5^4 * (2+log (wheel B))^264)

lemma capacity_log (hb : 0 < B) (hm : 1 ≤ M) (h : 2*N ≤ 2^(M^2)) :
    1+log (↑(wheel B*N:ℕ):ℝ) ≤ (2+log (wheel B))*(M:ℝ)^2 := by
  have hw := wheel_pos hb
  have hn := NeZero.pos N
  have he : N ≤ 2^(M^2) := (Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans h
  have hu : (1:ℝ) ≤ (M:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hm)
  have hl := log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ 2^(M^2) by exact_mod_cast he)
  rw [log_pow,Nat.cast_pow] at hl
  have ht := log_natCast_nonneg (wheel B)
  have hv := mul_le_mul_of_nonneg_right hu ht
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  linarith only [hu,hl,hv,mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
    linarith [log_two_lt_d9]) (sq_nonneg (M:ℝ))]

lemma spike_size (hb : 0 < B) (hm : 1 ≤ M) (h : 2*N ≤ 2^(M^2)) :
    spike B N ≤ spikeK B * (M:ℝ)^528 := by
  have hl := capacity_log hb hm h
  have he := pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _)) hl 264
  rw [mul_pow,←pow_mul] at he
  rw [spike,spikeK,mul_assoc (wheel B:ℝ),mul_assoc ((5:ℝ)^4)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity))
    (Nat.cast_nonneg _)


end
end Linnik2.Cubes.Words

end
