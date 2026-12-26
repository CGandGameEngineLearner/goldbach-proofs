import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U79
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger080 for the common LinnikFiveUnconditional environment.

/- LupinResult -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
variable {R : Bed} {o v' : Leaf}

def Single := ∀ R : Bed, R.Legal → ∀ o, Rules R o → duty R o ≤ rate R

def Pair := ∀ R : Bed, R.Legal → ∀ o v', Rules R o → Rules R v' → Couple R o v' 1.1 →
    ∀ r : ℝ, 0 ≤ r → r < rate R → rate R-(1-o.V)*r ≤ duty R o →
    v'.V*r < duty R v' → False

lemma offer (hs : Single) (hp : Pair) (h : R.Legal) : (tariff h).Pass R := by
  refine ⟨(bill R).le,?_,?_⟩
  · intro o ho
    rw [debit]
    exact hs R h o ho
  intro o w ho hw hc r hr
  rw [debit,debit,score,score]
  exact or_iff_not_imp_left.mpr fun h₁ =>
    le_of_not_gt fun h₂ => hp R h o w ho hw hc r hr.1 hr.2 (not_lt.mp h₁) h₂

theorem result (hs : Single) (hp : Pair) : Madrone.Schedule :=
  Criterion.schedule fun _ h => ⟨tariff h,offer hs hp h⟩

end Lupin

end
end Linnik2.Lotus

end

/- LupinListen -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
open Balsam (watch fine fine_pos)
open Mulberry (error)
variable [NeZero n] {d : ℕ} {c : Fin d → Fin n} {hn : 12 ∣ n}

lemma root_precise (hn : 12 ∣ n) (b : (ZMod 35)ˣ) :
    (𝔼 i : Fin n, root b i ^ 2) = 491712/(12*735^2) := by
  obtain ⟨e,r,h⟩ := Mint.score_exists (Caper.valid35 b).1 (Caper.valid35 b).2.1
    (Caper.valid35 b).2.2
  have he : (𝔼 i : Fin n, root b i ^ 2) = (𝔼 i, Mint.core e i ^ 2) := by
    unfold root
    rw [Cinnamon.time_mean hn (fun a => (Mint.score (Caper.clockKey b.val) a)^2)]
    exact Fintype.expect_equiv (Equiv.subRight r) _ _ (fun i => congrArg (· ^ 2) (h i))
  rw [he]
  simp only [Mint.core,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    div_pow,←sum_div,←Int.cast_pow,←Int.cast_sum,Mint.square_stem]
  norm_num

omit [NeZero n] in
lemma A_le {R : Bed} (h : R.Legal) : R.A ≤ 32 := by
  unfold Bed.A
  linarith only [h.inner.first,h.inner.corr,sq_nonneg (R.l-5.3)]

omit [NeZero n] in
lemma plain_read (h : (watch (gauge hn b W)).record fine u c) (p : Fin 7) (q : Fin 5) :
    |error (fun i => root b i^q.val * u i^p.val) c| ≤ fine := by
  simpa only [error,watch,Balsam.listen,Balsam.phase,Bool.false_eq_true,↓reduceIte,
    one_mul,root] using h.error_le fine_pos (b,p,q,false)

lemma wall_read (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) (p : Fin 7) (q : Fin 5) :
    |error (fun i => wall W i * (root b i^q.val * u i^p.val)) c| ≤ 6*fine := by
  have he := h.error_le fine_pos (b,p,q,true)
  have ha := A_nonneg hn b W
  have hp := pad_pos ha
  have hm : pad (bed b W).A ≤ 6 := by
    have hsq := pad_sq ha
    apply le_of_sq_le_sq _ (by norm_num)
    rw [hsq]
    unfold eps
    linarith only [A_le hR]
  simp only [watch,Balsam.listen,Balsam.phase,error,gauge,Aspen.supply_self,
    scale,↓reduceIte,div_mul_eq_mul_div,←expect_div,←sub_div,abs_div,abs_of_pos hp] at he
  refine ((div_le_iff₀ hp).mp he).trans ?_
  rw [mul_comm fine]
  exact mul_le_mul_of_nonneg_right hm fine_pos.le

end Lupin

end
end Linnik2.Lotus

end

/- LupinReads -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
open Balsam (watch fine fine_pos)
open Mulberry (error)
variable {d : ℕ} {c : Fin d → Fin n} {hn : 12 ∣ n}
def fuzz : ℝ := 0.000000000001

structure Sight (o : Leaf) (u g a : Fin d → ℝ) : Prop where
  box : ∀ i, u i ∈ Set.Icc (0:ℝ) 1
  m : |(𝔼 i, u i) - o.m| ≤ fuzz
  V : |(𝔼 i, u i^2) - o.V| ≤ fuzz
  H : |(𝔼 i, u i^3) - o.H| ≤ fuzz
  K : |(𝔼 i, u i^4) - o.K| ≤ fuzz
  y₀ : |(𝔼 i, g i*u i) - o.y₀| ≤ fuzz
  w₀ : |(𝔼 i, g i*u i^2) - o.w₀| ≤ fuzz
  y : |(𝔼 i, a i*u i) - o.y| ≤ fuzz
  w : |(𝔼 i, a i*u i^2) - o.w| ≤ fuzz

variable [NeZero n]
lemma sight (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) (hu : valid u) :
    Sight (leaf b W u) (u ∘ c) (root b ∘ c) (wall W ∘ c) := by
  have h₁ (p : Fin 7) (q : Fin 5) := (plain_read h p q).trans
    (show fine ≤ fuzz by norm_num [fine,fuzz])
  have h₂ (p : Fin 7) := (wall_read h hR p 0).trans
    (show 6*fine ≤ fuzz by norm_num [fine,fuzz])
  refine ⟨fun i => hu.2 _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [error,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul] using! h₁ 1 0
  · simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₁ 2 0
  · simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₁ 3 0
  · simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₁ 4 0
  · simpa only [error,Fin.val_one,pow_one] using! h₁ 1 1
  · simpa only [error,Fin.val_one,pow_one] using! h₁ 2 1
  · simpa only [error,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul] using! h₂ 1
  simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₂ 2

end Lupin

end
end Linnik2.Lotus

end

/- LupinPools -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
open Balsam (watch fine fine_pos)
open Mulberry (error)
variable {d : ℕ} {c : Fin d → Fin n} {hn : 12 ∣ n}
def rms : ℝ := 491712/(12*735^2)

structure Fields (R : Bed) (g a : Fin d → ℝ) : Prop where
  box : ∀ i, g i ∈ Set.Icc (-0.398:ℝ) 0.441
  g0 : |𝔼 i, g i| ≤ fuzz
  a0 : |𝔼 i, a i| ≤ fuzz
  gg : |(𝔼 i, g i^2) - rms| ≤ fuzz
  ag : |(𝔼 i, a i*g i) - (rms+0.27542*R.l)| ≤ fuzz
  aa : (𝔼 i, a i^2) ≤ R.A + 0.000000001

variable [NeZero n]

lemma mixed_base (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) :
    (𝔼 i, wall W i * root b i) = rms+0.27542*(bed b W).l := by
  rw [←corr_eq]
  have e (i : Fin n) : wall W i * root b i = root b i^2+root b i * gap b W i := by
    unfold gap
    ring
  simp only [e,expect_add_distrib,root_precise hn,rms,Balsam.dot]

lemma wall_bound (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) :
    (𝔼 i, (wall W ∘ c) i^2) ≤ (bed b W).A + 0.000000001 := by
  have h₁ := h.2
  have ha := A_nonneg hn b W
  have hp := add_pos_of_nonneg_of_pos ha eps_pos
  change (𝔼 i, (gauge hn b W).field n (c i)^2) ≤ 1+fine at h₁
  simp only [gauge,Aspen.supply_self,scale,div_pow,←expect_div,pad_sq ha] at h₁
  refine ((div_le_iff₀ hp).mp h₁).trans ?_
  have h₂ := A_le hR
  unfold eps fine
  linarith only [h₂]

lemma fields (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) :
    Fields (bed b W) (root b ∘ c) (wall W ∘ c) := by
  have h₁ (q : Fin 5) := (plain_read h 0 q).trans
    (show fine ≤ fuzz by norm_num [fine,fuzz])
  have h₂ (q : Fin 5) := (wall_read h hR 0 q).trans
    (show 6*fine ≤ fuzz by norm_num [fine,fuzz])
  refine ⟨fun i => Aspen.range_root _ _,?_,?_,?_,?_,wall_bound h hR⟩
  · simpa only [error,Fin.val_zero,Fin.val_one,pow_one,pow_zero,mul_one,
      Aspen.root_zero hn,sub_zero] using! h₁ 1
  · simpa only [error,Fin.val_zero,pow_zero,mul_one,Aspen.wall_zero,sub_zero] using! h₂ 0
  · have he := h₁ 2
    simp only [error,Fin.val_zero,pow_zero,mul_one] at he
    unfold rms
    rw [←root_precise hn b]
    exact he
  simpa only [error,Fin.val_zero,Fin.val_one,pow_one,pow_zero,mul_one,
    mixed_base hn] using! h₂ 1

end Lupin

end
end Linnik2.Lotus

end

/- LupinDisk -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
open Balsam (watch fine fine_pos cross AtSample)
variable {R : Bed} {o o' : Leaf}

structure Disk (R : Bed) (o o' : Leaf) (z : ℝ) (d : ℕ) (u v g a : Fin d → ℝ) : Prop where
  left : Sight o u g a
  right : Sight o' v g a
  field : Fields R g a
  joint : ∀ i, u i^2+v i^2 ≤ 1+fine^2
  cov : |(𝔼 i, u i*v i) - (o.m*o'.m+z)| ≤ 2*fuzz

def Common (R : Bed) (o o' : Leaf) (z : ℝ) :=
  ∃ (d : ℕ) (_ : NeZero d) (u v g a : Fin d → ℝ), Disk R o o' z d u v g a

lemma covariance {d : ℕ} [NeZero d] {u v g a : Fin d → ℝ}
    (hu : Sight o u g a) (hv : Sight o' v g a)
    (hm : o.m ∈ Set.Icc (0:ℝ) 1) (hn : o'.m ∈ Set.Icc (0:ℝ) 1) :
    |(𝔼 i, u i*v i) - (o.m*o'.m+(𝔼 i, (u i-o.m)*(v i-o'.m)))| ≤ 2*fuzz := by
  have h := Balsam.abs_add_mul (a:=o'.m) (b:=o.m) hu.m hv.m
  rw [abs_of_nonneg hn.1,abs_of_nonneg hm.1] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hm.2,hn.2] : o'.m + o.m ≤ 2) (by norm_num [fuzz])))
  simp only [sub_mul,mul_sub,expect_sub_distrib,←mul_expect,←expect_mul,
    expect_const univ_nonempty]
  exact le_of_eq (congrArg _ (by ring))

variable [NeZero n]
lemma common (hn : 12 ∣ n) (hR : (bed b W).Legal) (hu : valid u) (hv : valid v)
    (h : AtSample (gauge hn b W) u v z) :
    Common (bed b W) (leaf b W u) (leaf b W v) z := by
  obtain ⟨d,hd,c,rfl,h₁,h₂,h₃⟩ := h
  have ha := sight h₁ hR hu
  have hb := sight h₂ hR hv
  exact ⟨d,hd,_,_,_,_,ha,hb,fields h₁ hR,h₃,
    covariance ha hb (Mulberry.mean_mem hu) (Mulberry.mean_mem hv)⟩

end Lupin

end
end Linnik2.Lotus

end

/- IrisPoint -/
section
namespace Linnik2.Iris
open Linnik2.Cord hiding Table req point point_algebra point_sound
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

def req (a f g h c x y : ℝ) := a*x + f*x^2 - g*x^3 + h*x^4 + c*(x-y)^2

set_option maxHeartbeats 600000 in
lemma point_algebra {N M A R F G H C L E U V K B D u v i j : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hv : 0 < v) (hD : 0 < D)
    (h : (A*i*N^3+F*i^2*N^2+H*i^4+C*(i^2+j^2)*N^2+U*N^4)*(2*D*v^2)
     + L*N^3*(K*u^2*(N+j)+2*v^2*N*B) ≤
    (2*C*i*j*N^2+(E+V)*N^4+R*i*N^3+G*i^3*N)*(2*D*v^2) + L*N^3*(4*K*u*v*i)) :
    req (A/M-R/M) (F/M) (G/M) (H/M) (C/M) (i/N) (j/N) + U/M ≤
      L/M * (2*(K/D)*(u/v)*(i/N) - (K/D)*(u/v)^2/2*(1+j/N) - B/D) +
        E/M + V/M := by
  unfold req
  field_simp
  linarith only [h]

lemma point_sound {N M A R F G H C L E U V P Q u v i j n : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hv : 0 < v) (hQ : 0 < Q)
    (h : point N M A R F G H C L E U V (tilt P Q n) (debit P Q n) (denom Q n) u v i j = true) :
    req (A/M-R/M) (F/M) (G/M) (H/M) (C/M) (i/N) (j/N) + (U:ℝ)/M ≤
      (L:ℝ)/M * line n (P/Q) (u/v) (i/N) (j/N) + (E:ℝ)/M + (V:ℝ)/M := by
  simp only [point,decide_eq_true_eq] at h
  have hp := point_algebra (A:=(A:ℝ)) (R:=(R:ℝ)) (H:=(H:ℝ)) (F:=(F:ℝ)) (G:=(G:ℝ)) (C:=(C:ℝ)) (L:=(L:ℝ)) (E:=(E:ℝ))
    (U:=(U:ℝ)) (V:=(V:ℝ)) (K:=(tilt P Q n:ℝ)) (B:=(debit P Q n:ℝ))
    (u:=(u:ℝ)) (i:=(i:ℝ)) (j:=(j:ℝ)) (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM)
    (Nat.cast_pos.mpr hv) (denom_pos hQ n) (by exact_mod_cast h)
  have hd := (denom_pos hQ n).ne'
  rw [tilt_eq P Q n hQ, debit_eq P Q n hQ,mul_div_cancel_left₀ _ hd,
    mul_div_cancel_left₀ _ hd] at hp
  refine hp.trans_eq ?_
  unfold line tax
  ring

end
end Linnik2.Iris

end

/- IrisScan -/
section
namespace Linnik2.Iris
open Linnik2.Cord hiding Table req point point_algebra point_sound
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t a b c : ℝ} {n i j d : ℕ}

namespace Table

variable (T : Table)

def X (i : ℕ) : ℝ := (i:ℝ)/T.N
def Y (i : ℕ) : ℝ := (T.W i:ℝ)/T.M

def cost (x y : ℝ) := req ((T.A:ℝ)/T.M-(T.R:ℝ)/T.M) ((T.F:ℝ)/T.M) ((T.G:ℝ)/T.M) ((T.H:ℝ)/T.M) ((T.C:ℝ)/T.M) x y

def affine (i j : ℕ) (x y : ℝ) :=
  (T.L:ℝ)/T.M * line T.n ((T.P i j:ℝ)/T.Q) ((u i:ℝ)/T.v j) x y + (T.E:ℝ)/T.M

lemma corners (hs : T.scan = true) (hi : i < T.N) (hj : j < T.N) :
    let check := fun l h => T.cost (T.X l) (T.X h) + T.Y l ≤
      T.affine i j (T.X l) (T.X h) + T.Y h
    ((check i j ∧ check i (j+1)) ∧ check (i+1) j) ∧ check (i+1) (j+1) := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hs
  have hh := hs.2 i hi j hj
  simp only [quad,Bool.and_eq_true] at hh
  have hv : 0 < T.v j := Nat.succ_pos _
  exact ⟨⟨⟨point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.1.1.1,
    point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.1.1.2⟩,
    point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.1.2⟩,
    point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.2⟩

end Table

end
end Linnik2.Iris

end

/- IrisBlend -/
section
namespace Linnik2.Iris
open Linnik2.Cord hiding Table req point point_algebra point_sound
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

namespace Table
variable (T : Table)

lemma bend {f g k : ℝ} (a b c : ℝ) (hk : 0 < k) (ht : 3*g^2 ≤ 8*k*f) :
    0 ≤ f-g*(a+b+c)+k*(a^2+b^2+c^2+a*b+b*c+a*c) := by
  apply nonneg_of_mul_nonneg_right _ hk
  linarith only [ht,sq_nonneg (4*k*(a+b+c)-3*g),sq_nonneg (k*(a-b)),
    sq_nonneg (k*(b-c)),sq_nonneg (k*(a-c))]

lemma curvature (hN : 0 < T.M) (a b c : ℝ) :
    0 ≤ (T.F:ℝ)/T.M + (T.C:ℝ)/T.M - (T.G:ℝ)/T.M*(a+b+c) +
    (T.H:ℝ)/T.M*(a^2+b^2+c^2+a*b+b*c+a*c) := by
  apply bend _ _ _ (div_pos (Nat.cast_pos.mpr T.ht) (Nat.cast_pos.mpr hN))
  have h : 3*(T.G:ℝ)^2 ≤ 8*T.H*(T.F+T.C) := by exact_mod_cast T.convex
  have hp : (0:ℝ) < T.M := Nat.cast_pos.mpr hN
  field_simp
  exact h

set_option maxHeartbeats 600000 in
lemma mix_left (hM : 0 < T.M) (hu : u ∈ Set.Icc (0:ℝ) 1) (a b y r s z : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (h1 : T.cost a y + r ≤ T.affine i j a y + z)
    (h2 : T.cost b y + s ≤ T.affine i j b y + z) :
    T.cost (mix a b u) y + mix r s u ≤ T.affine i j (mix a b u) y + z := by
  have hh := mix_bound hu h1 h2
  refine le_trans ?_ (hh.trans_eq ?_)
  · unfold cost req mix
    have h := sub_nonneg.mpr hu.2
    have h' := hu.1
    have hp := T.curvature hM a b (mix a b u)
    have hn := mul_nonneg hp (mul_nonneg (mul_nonneg h' h) (sq_nonneg (a-b)))
    unfold mix at hn
    linarith only [hn]
  · unfold affine line mix
    ring

lemma mix_right (hu : u ∈ Set.Icc (0:ℝ) 1) (a b x r s z : ℝ)
    (h1 : T.cost x a + z ≤ T.affine i j x a + r)
    (h2 : T.cost x b + z ≤ T.affine i j x b + s) :
    T.cost x (mix a b u) + z ≤ T.affine i j x (mix a b u) + mix r s u := by
  have hh := mix_bound hu h1 h2
  refine le_trans ?_ (hh.trans_eq ?_)
  · unfold cost req mix
    have h := sub_nonneg.mpr hu.2
    have h' := hu.1
    linear_combination ((T.C:ℝ)/T.M)*u*(1-u) * neg_nonpos.mpr (sq_nonneg (a-b))
  · unfold affine line mix
    ring

end Table

end
end Linnik2.Iris

end

/- IrisCover -/
section
namespace Linnik2.Iris
open Linnik2.Cord hiding Table req point point_algebra point_sound
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

namespace Table
variable (T : Table)

def carrier (x z : ℝ) : Prop := ∃ i : ℕ, i < T.N ∧
  ∃ u ∈ Set.Icc (0:ℝ) 1, mix (T.X i) (T.X (i+1)) u = x ∧ mix (T.Y i) (T.Y (i+1)) u = z

lemma cover (hN : 0 < T.N) (hx : x ∈ Set.Icc (0:ℝ) 1) : ∃ z, T.carrier x z := by
  let i := min ⌊x*T.N⌋₊ (T.N-1)
  let u := x*T.N - i
  have hi : i < T.N := (min_le_right _ _).trans_lt (by omega)
  have h1 : (i:ℝ) ≤ x*T.N :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hx.1 (by positivity)))
  have h2 : x*T.N ≤ (i:ℝ)+1 := by
    by_cases h : ⌊x*T.N⌋₊ ≤ T.N-1
    · simpa only [i,min_eq_left h] using (Nat.lt_floor_add_one (x*T.N)).le
    · have e : T.N = i+1 := by unfold i; omega
      refine (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2).trans_eq ?_
      exact_mod_cast e
  refine ⟨_,i,hi,u,⟨sub_nonneg.mpr h1,sub_le_iff_le_add'.mpr h2⟩,?_,rfl⟩
  unfold u mix X
  push_cast
  field_simp
  ring

lemma pair (hs : T.scan = true) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : T.carrier x a) (hb : T.carrier y b) :
    T.cost x y + a ≤ T.L/(T.M:ℝ) * earn T.n x y + T.E/(T.M:ℝ) + b := by
  obtain ⟨i,hi,u,hu,rfl,rfl⟩ := ha
  obtain ⟨j,hj,v,hv,rfl,rfl⟩ := hb
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := T.corners hs hi hj
  have hM : 0 < T.M := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hs).1 :
    0 < T.N ∧ 0 < T.M ∧ 0 < T.Q).2.1
  have ha := T.mix_left hM hu _ _ _ _ _ _ (by unfold X; positivity) (by unfold X; positivity) h1 h3
  have hb := T.mix_left hM hu _ _ _ _ _ _ (by unfold X; positivity) (by unfold X; positivity) h2 h4
  refine (T.mix_right hv _ _ _ _ _ _ ha hb).trans ?_
  unfold affine
  gcongr
  exact line_le _ (by positivity) hx.1 hy.1 _

end Table

end
end Linnik2.Iris

end

/- IrisMean -/
section
namespace Linnik2.Iris
open Linnik2.Cord hiding Table req point point_algebra point_sound want
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

def want (a f g h c : ℝ) (v : Fin d → ℝ) :=
  a*(𝔼 i, v i)+f*(𝔼 i, v i^2)-g*(𝔼 i, v i^3)+h*(𝔼 i, v i^4)+c*(𝔼 i, (v i-v (finRotate d i))^2)

theorem Table.bound [NeZero d] (T : Table) (hs : T.scan = true) (v : Fin d → ℝ)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    want (T.A/(T.M:ℝ)-T.R/(T.M:ℝ)) (T.F/(T.M:ℝ)) (T.G/(T.M:ℝ)) (T.H/(T.M:ℝ)) (T.C/(T.M:ℝ)) v ≤
      T.L/(T.M:ℝ)*pressure T.n v + T.E/(T.M:ℝ) := by
  have hN : 0 < T.N := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hs).1 :
    0 < T.N ∧ 0 < T.M ∧ 0 < T.Q).1
  choose z hz using fun i => T.cover hN (hv i)
  have he : (𝔼 i, z (finRotate d i)) = 𝔼 i, z i := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,Equiv.sum_comp (finRotate d) z]
  have hh := expect_le_expect (s:=univ) fun i _ =>
    T.pair hs (hv i) (hv (finRotate d i)) (hz i) (hz _)
  simp only [cost,req,expect_sub_distrib,expect_add_distrib,←mul_expect,he] at hh
  have hc : (𝔼 _i : Fin d, (T.E:ℝ)/T.M) = T.E/(T.M:ℝ) := by
    simp [expect_eq_sum_div_card]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  rw [hc] at hh
  exact le_of_add_le_add_right hh

end
end Linnik2.Iris

end

/- IrisCut1 -/
section
namespace Linnik2.Iris
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cut1 {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    (-0.8)*plain d v + 4.55*squared d v + (-6)*(𝔼 i, v i^3) + 2.936*(𝔼 i, v i^4) +
      0.182*roughness v ≤ 0.348106 := by
  have hh := Table.bound _ scan1 v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [card1,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.Iris

end

/- IrisCut2 -/
section
namespace Linnik2.Iris
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cut2 {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    (-0.991)*plain d v + 4.85*squared d v + (-6)*(𝔼 i, v i^3) + 2.83*(𝔼 i, v i^4) +
      0.276*roughness v ≤ 0.351198 := by
  have hh := Table.bound _ scan2 v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [card2,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.Iris

end

/- IrisCut3 -/
section
namespace Linnik2.Iris
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cut3 {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    (-1.04)*plain d v + 5.0*squared d v + (-6)*(𝔼 i, v i^3) + 2.73*(𝔼 i, v i^4) +
      0.275*roughness v ≤ 0.35822 := by
  have hh := Table.bound _ scan3 v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [card3,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.Iris

end

/- IrisCut4 -/
section
namespace Linnik2.Iris
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cut4 {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    (-0.203)*plain d v + 3.47*squared d v + (-6.0)*(𝔼 i, v i^3) + 3.496*(𝔼 i, v i^4) +
      0.393*roughness v ≤ 0.425106 := by
  have hh := Table.bound _ scan4 v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [card4,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.Iris

end

/- IrisCut5 -/
section
namespace Linnik2.Iris
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cut5 {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    (-0.182)*plain d v + 1.8*squared d v + (-2)*(𝔼 i, v i^3) + 1.05*(𝔼 i, v i^4) +
      0.18*roughness v ≤ 0.348839 := by
  have hh := Table.bound _ scan5 v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [card5,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.Iris

end

/- IrisCut6 -/
section
namespace Linnik2.Iris
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cut6 {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    (-0.35)*plain d v + 2*squared d v + (-2)*(𝔼 i, v i^3) + 1.04*(𝔼 i, v i^4) +
      0.27*roughness v ≤ 0.356099 := by
  have hh := Table.bound _ scan6 v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [card6,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.Iris

end

/- IrisCut7 -/
section
namespace Linnik2.Iris
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cut7 {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    (0.224)*plain d v + 0.34*squared d v + (0.0)*(𝔼 i, v i^3) + 0.124*(𝔼 i, v i^4) +
      0.198*roughness v ≤ 0.376582 := by
  have hh := Table.bound _ scan7 v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [card7,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.Iris

end

/- IrisCut8 -/
section
namespace Linnik2.Iris
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section

theorem cut8 {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    (0.28)*plain d v + 0.0*squared d v + (0.0)*(𝔼 i, v i^3) + 0.433*(𝔼 i, v i^4) +
      0.32*roughness v ≤ 0.375106 := by
  have hh := Table.bound _ scan8 v hv.1.2
  have ht : Cord.pressure 32 v ≤ 0.346702 := hv.2.2.2.2.2.2.2.2
  simp only [card8,want] at hh
  unfold plain squared roughness
  norm_num at hh ⊢
  linarith only [ht,hh]

end
end Linnik2.Iris

end

/- IrisResult -/
section
namespace Linnik2.Iris
open Finset Real Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section
structure Faces (m V J H K : ℝ) : Prop where
  row1 : (-0.8)*m + 4.55*V + (-6)*H + 2.936*K + 0.182*J ≤ 0.348106
  row2 : (-0.991)*m + 4.85*V + (-6)*H + 2.83*K + 0.276*J ≤ 0.351198
  row3 : (-1.04)*m + 5.0*V + (-6)*H + 2.73*K + 0.275*J ≤ 0.35822
  row4 : (-0.203)*m + 3.47*V + (-6.0)*H + 3.496*K + 0.393*J ≤ 0.425106
  row5 : (-0.182)*m + 1.8*V + (-2)*H + 1.05*K + 0.18*J ≤ 0.348839
  row6 : (-0.35)*m + 2*V + (-2)*H + 1.04*K + 0.27*J ≤ 0.356099
  row7 : (0.224)*m + 0.34*V + (0.0)*H + 0.124*K + 0.198*J ≤ 0.376582
  row8 : (0.28)*m + 0.0*V + (0.0)*H + 0.433*K + 0.32*J ≤ 0.375106

lemma faces {d : ℕ} [NeZero d] {v : Fin d → ℝ} (hv : fair v) :
    Faces (plain d v) (squared d v) (roughness v) (𝔼 i, v i^3) (𝔼 i, v i^4) :=
  ⟨cut1 hv, cut2 hv, cut3 hv, cut4 hv, cut5 hv, cut6 hv, cut7 hv, cut8 hv⟩

end
end Linnik2.Iris

end

/- IrisMid -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
variable {X Y Z L N C : ℝ}

def Dual (X Y Z C L N : ℝ) :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    (max 0 (a*L+b*N))^2 ≤ C*(a^2*X+b^2*Y+2*a*b*Z)

def inside (X Y Z C L N : ℝ) :=
  Y*L^2+X*N^2-2*Z*L*N ≤ C*(X*Y-Z^2)

lemma Dual.flip (h : Dual X Y Z C L N) : Dual Y X Z C N L := by
  intro a b ha hb
  rw [add_comm (a*N),add_comm (a^2*Y),mul_right_comm (2:ℝ) a b]
  exact h b a hb ha

lemma inside.flip (h : inside Y X Z C N L) : inside X Y Z C L N := by
  unfold inside at *
  linarith only [h]

lemma Dual.side (h : Dual X Y Z C L N) (hX : 0 < X) (hD : 0 < X*Y-Z^2)
    (hL : 0 ≤ L) (hN : X*N ≤ Z*L) :
    ∃ t, N ≤ t ∧ inside X Y Z C L t := by
  have h₁ := h 1 0 (by norm_num) le_rfl
  simp only [one_mul,zero_mul,mul_zero,add_zero,max_eq_right hL,one_pow,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h₁
  refine ⟨Z*L/X,(le_div_iff₀ hX).mpr (by rw [mul_comm];exact hN),?_⟩
  unfold inside
  apply le_of_mul_le_mul_left _ hX
  have ha := mul_le_mul_of_nonneg_right h₁ hD.le
  field_simp
  linarith only [ha,mul_le_mul_of_nonneg_left ha hX.le]

lemma Dual.mid (h : Dual X Y Z C L N) (hX : 0 < X) (hD : 0 < X*Y-Z^2)
    (ha : 0 ≤ Y*L-Z*N) (hb : 0 ≤ X*N-Z*L) : inside X Y Z C L N := by
  let a := Y*L-Z*N
  let b := X*N-Z*L
  let p := a*L+b*N
  have hp : 0 ≤ p := by
    apply nonneg_of_mul_nonneg_right _ hX
    unfold p a b
    linarith only [mul_nonneg hD.le (sq_nonneg L),sq_nonneg (X*N-Z*L)]
  have hq := h a b ha hb
  change (max 0 p)^2 ≤ _ at hq
  rw [max_eq_right hp] at hq
  have he : a^2*X+b^2*Y+2*a*b*Z = (X*Y-Z^2)*p := by unfold p a b; ring
  rw [he,←mul_assoc,sq] at hq
  have h₁ : p ≤ C*(X*Y-Z^2) := by
    rcases hp.eq_or_lt with h₀|h₀
    · rw [←h₀]
      have hc : 0 ≤ C := by
        apply nonneg_of_mul_nonneg_left _ hX
        have hh := (sq_nonneg _).trans (h 1 0 (by norm_num) le_rfl)
        simpa using hh
      exact mul_nonneg hc hD.le
    exact le_of_mul_le_mul_right hq h₀
  unfold inside
  unfold p a b at h₁
  linarith only [h₁]

end IrisDual

end
end Linnik2.Lotus

end

/- IrisComplete -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
variable {X Y Z L N C : ℝ}
private lemma positive (h : Dual X Y Z C L N) (hX : 0 < X) (hY : 0 < Y)
    (hD : 0 < X*Y-Z^2) (hL : 0 < L) :
    ∃ l n, L ≤ l ∧ N ≤ n ∧ inside X Y Z C l n := by
  by_cases hn : X*N ≤ Z*L
  · obtain ⟨t, ht, hi⟩ := h.side hX hD hL.le hn
    exact ⟨L,t,le_rfl,ht,hi⟩
  have hb := sub_pos.mpr (lt_of_not_ge hn)
  by_cases ha : 0 ≤ Y*L-Z*N
  · exact ⟨_,_,le_rfl,le_rfl,h.mid hX hD ha hb.le⟩
  have hz : 0 < Z := by
    by_contra! h0
    have hy := mul_nonneg_of_nonpos_of_nonpos h0 (le_of_not_ge ha)
    linarith only [mul_pos hD hL,mul_pos hY hb,hy,hb,
      mul_nonpos_of_nonpos_of_nonneg h0 hb.le, mul_neg_of_pos_of_neg hX (lt_of_not_ge ha)]
  have hN := pos_of_mul_pos_right ((mul_pos hz hL).trans (lt_of_not_ge hn)) hX.le
  obtain ⟨t, ht, hi⟩ := h.flip.side hY (by rwa [mul_comm Y]) hN.le
    (sub_nonpos.mp (le_of_not_ge ha))
  exact ⟨t,N,ht,le_rfl,hi.flip⟩

lemma Dual.complete (h : Dual X Y Z C L N) (hX : 0 < X) (hY : 0 < Y)
    (hD : 0 < X*Y-Z^2) : ∃ l n, L ≤ l ∧ N ≤ n ∧ inside X Y Z C l n := by
  rcases lt_or_ge 0 L with hl|hl
  · exact positive h hX hY hD hl
  rcases lt_or_ge 0 N with hn|hn
  · obtain ⟨n,l,t,u,v⟩ := positive h.flip hY hX (by rwa [mul_comm Y]) hn
    exact ⟨l,n,u,t,v.flip⟩
  have hc : 0 ≤ C := by
    apply nonneg_of_mul_nonneg_left _ hX
    have hh := (sq_nonneg _).trans (h 1 0 (by norm_num) le_rfl)
    simpa using hh
  exact ⟨0,0,hl,hn,by simpa [inside] using mul_nonneg hc hD.le⟩

def Gram (X Y Z C L N : ℝ) :=
  ∀ a b c : ℝ, 0 ≤ X*a^2+Y*b^2+C*c^2+2*Z*a*b+2*L*a*c+2*N*b*c

lemma inside.gram (h : inside X Y Z C L N) (hX : 0 < X) (hD : 0 < X*Y-Z^2) :
    Gram X Y Z C L N := by
  intro a b c
  apply nonneg_of_mul_nonneg_right _ (mul_pos hX hD)
  unfold inside at h
  linarith only [mul_nonneg hD.le (sq_nonneg (X*a+Z*b+L*c)),
    sq_nonneg ((X*Y-Z^2)*b+(X*N-Z*L)*c),
    mul_le_mul_of_nonneg_right h (mul_nonneg hX.le (sq_nonneg c))]

end IrisDual

end
end Linnik2.Lotus

end

/- IrisProj -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
variable {X Y Z L N C H K : ℝ}

lemma disc (h : ∀ a b : ℝ, 0 ≤ X*a^2 + 2*a*b*Z + Y*b^2) (hx : 0 < X) :
    Z^2 ≤ X*Y := by
  apply le_of_mul_le_mul_left _ hx
  linarith only [h (-Z) X]

lemma combine (hx : 0 ≤ X) (hy : 0 ≤ Y) (hl : 0 ≤ L) (hn : 0 ≤ N)
    (hz : Z^2 ≤ X*Y) (hc : C^2 ≤ L*N) : (Z+C)^2 ≤ (X+L)*(Y+N) := by
  have h : 2*Z*C ≤ X*N+Y*L := by
    have hh := mul_le_mul hz hc (sq_nonneg _) (mul_nonneg hx hy)
    nlinarith only [hh,sq_nonneg (X*N-Y*L),mul_nonneg hx hn,mul_nonneg hy hl]
  linarith only [h,hz,hc]

lemma shifted (hx : 0 ≤ X) (hy : 0 ≤ Y) (hl : 0 ≤ L) (hn : 0 ≤ N)
    (hz : Z^2 ≤ (X+11*eps)*(Y+11*eps))
    (hc : C^2 ≤ (L+eps)*(N+eps)) :
    (Z+C)^2 ≤ (X+L+12*eps)*(Y+N+12*eps) := by
  have h := eps_pos
  convert combine (by positivity) (by positivity) (by positivity) (by positivity) hz hc using 1
  ring

lemma enlarge (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hz : Z^2 ≤ (X+12*eps)*(Y+12*eps)) (k : ℕ) (hk : k ≠ 0) :
    0 < (X+20*eps)^k*(Y+20*eps)^k-(Z^k)^2 := by
  rw [sub_pos,←mul_pow,←pow_mul,mul_comm k,pow_mul]
  apply pow_lt_pow_left₀ _ (sq_nonneg _) hk
  unfold eps at *
  linarith only [hx,hy,hz]

lemma projection (hx : 0 ≤ X) (hc : 0 < C) (h : Projection X Y Z H K C) :
    Z^2 ≤ (X+11*eps)*(Y+11*eps) := by
  have he := eps_pos
  apply disc _ (by positivity)
  intro a b
  have ha := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h a b)) hc
  linarith only [ha]

lemma strict_gram (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : 0 ≤ C)
    (hz : Z^2 ≤ (X+12*eps)*(Y+12*eps)) (k : ℕ) (hk : k ≠ 0)
    (h : Dual ((X+2*eps)^k) ((Y+2*eps)^k) (Z^k) C L N) :
    ∃ l n, L ≤ l ∧ N ≤ n ∧
      Gram ((X+20*eps)^k) ((Y+20*eps)^k) (Z^k) C l n := by
  have he := eps_pos
  have h₁ : Dual ((X+20*eps)^k) ((Y+20*eps)^k) (Z^k) C L N := by
    intro a b ha hb
    refine (h a b ha hb).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hc)
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [he]) k) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [he]) k) (sq_nonneg _))
  have h₂ := enlarge hx hy hz k hk
  obtain ⟨l,n,hl,hn,hi⟩ := h₁.complete (by positivity) (by positivity) h₂
  exact ⟨l,n,hl,hn,hi.gram (by positivity) h₂⟩

end IrisDual

end
end Linnik2.Lotus

end

/- IrisAxis -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Balsam (Wing Plane)
def twoRate (x : ℝ) := pad x*(√2)^2
def high (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :=
  quad (Madrone.bin b W) (centre u)

structure Side (b : (ZMod 35)ˣ) (W : Point n) (x : ℝ) (cost : Leaf → ℝ)
    (A : Plane 2 n) : Prop where
  head : ∀ u, valid u → twoRate x * A.base u = high b W u
  extra : ∀ u, valid u → A.extra u = cost (leaf b W u)

omit [Fintype I] in
lemma pair_scale (σ : Equiv.Perm I) (f : I × I → ℝ) (x : ℝ) :
    pair σ (scale x f) = scale x (pair σ f) := by
  ext i
  simp only [scale,pair,mask_scale]

lemma quad_scale (K : Balsam.Q n) (f : Fin n → ℝ) (x : ℝ) :
    quad (scale x K) f = quad K f / pad x := by
  simp only [quad,scale,Balsam.dot,div_mul_eq_mul_div,←expect_div]

lemma side_head {A : Plane 2 n} {F : Wing n} (hx : 0 ≤ x) (K : Balsam.Q n)
    (ha : F.Represents 2 (fun u => quad (scale x K) (centre u)) A) (hu : valid u) :
    twoRate x * A.base u = quad K (centre u) := by
  rw [twoRate,mul_assoc,(ha hu).1]
  change pad x * quad (scale x K) (centre u) = _
  rw [quad_scale,mul_div_cancel₀ _ (pad_pos hx).ne']

lemma raw_side (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Side b W ((bed b W).B^2) (fun _ => 0) A := by
  let K := Madrone.bin b W
  have h : var K ≤ (bed b W).B^2 := by
    rw [bed,sq_sqrt (dot_nonneg _)]
    exact (Balsam.dot_self K).symm.le
  obtain ⟨A,hA⟩ := Wing.raw_square _ (norm_scaled h)
  refine ⟨A,fun u hu => side_head (sq_nonneg _) K hA hu,?_⟩
  exact fun u hu => Wing.raw_extra hA hu

lemma smooth_side (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Side b W ((bed b W).P^2) slow A := by
  let K := Madrone.bin b W
  let σ := finRotate n
  have h : var (pair σ K) ≤ (bed b W).P^2 := by
    rw [bed,sq_sqrt (dot_nonneg _)]
    exact (Balsam.dot_self _).symm.le
  have ht := norm_scaled h
  rw [←pair_scale] at ht
  obtain ⟨A,hA⟩ := Wing.smoothed_square σ _ ht
  refine ⟨A,fun u hu => side_head (sq_nonneg _) K hA hu,?_⟩
  intro u hu
  rw [Wing.smooth_extra _ hA hu,slow,leaf_J]

end IrisDual

end
end Linnik2.Lotus

end

/- IrisSquare -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Balsam (Wing Plane)
variable {E F S T X Y Z L N C : ℝ}
def trimQ (x : ℝ) := x-0.00000001
lemma twoRate_sq (hx : 0 ≤ x) : twoRate x ^ 2 = 4*(x+eps) := by
  rw [twoRate,mul_pow,pad_sq hx,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma twoRate_pos (hx : 0 ≤ x) : 0 < twoRate x :=
  mul_pos (pad_pos hx) (by positivity)

lemma trimQ_le (hx : 0 ≤ x) (hr : x ≤ 110) (p : ℝ) :
    trimQ (twoRate x*p) ≤ twoRate x*(p-2*eps) := by
  have ht : twoRate x ≤ 25 := by
    apply (sq_le_sq₀ (twoRate_pos hx).le (by norm_num : (0:ℝ) ≤ 25)).mp
    rw [twoRate_sq hx,eps]; linarith only [hr]
  unfold trimQ eps
  linarith only [ht]

lemma lift_square (hx : 0 ≤ x) (hr : x ≤ 110)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    max 0 (a*(E-2*eps)+b*(F-2*eps))^2 ≤ (1+eps)*
      (a^2*((S+2*eps)/2)^2+b^2*((T+2*eps)/2)^2+2*a*b*((X+r)/2)^2)) :
    Dual ((S+2*eps)^2) ((T+2*eps)^2) ((X+r)^2) ((1+eps)*(x+eps))
      (trimQ (twoRate x*E)) (trimQ (twoRate x*F)) := by
  intro a b ha hb
  have hp := (twoRate_pos hx).le
  have h₁ := max_le (mul_nonneg hp (le_max_left (0:ℝ) (a*(E-2*eps)+b*(F-2*eps))))
    (show a*trimQ (twoRate x*E)+b*trimQ (twoRate x*F) ≤
      twoRate x * max 0 (a*(E-2*eps)+b*(F-2*eps)) by
      refine (add_le_add (mul_le_mul_of_nonneg_left (trimQ_le hx hr E) ha)
        (mul_le_mul_of_nonneg_left (trimQ_le hx hr F) hb)).trans ?_
      rw [mul_left_comm a,mul_left_comm b,←mul_add]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
  refine (pow_le_pow_left₀ (le_max_left _ _) h₁ 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h a b ha hb) (sq_nonneg _)).trans_eq ?_
  rw [twoRate_sq hx]
  ring

lemma Dual.pos_left (h : Dual X Y Z C (trimQ L) N)
    (hx : 0 ≤ X) (hz : 0 ≤ Z) (hc : 0 ≤ C) :
    Dual X Y Z C (trimQ (max 0 L)) N := by
  rcases le_total 0 L with hl|hl
  · rwa [max_eq_right hl]
  rw [max_eq_left hl]
  intro a b ha hb
  refine (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl ?_) 2).trans
    ((h 0 b le_rfl hb).trans (mul_le_mul_of_nonneg_left ?_ hc))
  · unfold trimQ
    linarith only [ha]
  · simp only [zero_mul,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow, add_zero,zero_add]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))

lemma Dual.positive (h : Dual X Y Z C (trimQ L) (trimQ N))
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hc : 0 ≤ C) :
    Dual X Y Z C (trimQ (max 0 L)) (trimQ (max 0 N)) :=
  ((h.pos_left hx hz hc).flip.pos_left hy hz hc).flip

end IrisDual

end
end Linnik2.Lotus

end

/- IrisTandem -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Balsam (Plane)
variable {S T X Y Z L N C : ℝ} {A B : Plane 2 n} {cost : Leaf → ℝ}
def upper (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :=
  max 0 (high b W u)

def QuadRule (x L N S T z r : ℝ) :=
  Dual ((S+2*eps)^2) ((T+2*eps)^2) ((z+r)^2) ((1+eps)*(x+eps))
    (trimQ L) (trimQ N)

lemma Side.joint (ha : Side b W x cost A) (hx : 0 ≤ x) (hr : x ≤ 110)
    (hu : valid u) (hv : valid v) (h : A.Price eps u v z) :
    ∃ r : ℝ, |r| ≤ √(cost (leaf b W u)+eps)*√(cost (leaf b W v)+eps) ∧
      QuadRule x (upper b W u) (upper b W v)
      ((leaf b W u).S+cost (leaf b W u)) ((leaf b W v).S+cost (leaf b W v)) z r := by
  obtain ⟨r,hr',hh⟩ := h
  rw [Plane.capacity,ha.extra _ hu,ha.extra _ hv] at hr'
  refine ⟨r,hr',?_⟩
  simp only [Plane.diagFee,Plane.scale,ha.extra _ hu,ha.extra _ hv] at hh
  rw [upper,upper,←ha.head _ hu,←ha.head _ hv]
  have he := eps_pos
  exact (lift_square hx hr hh).positive (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by positivity)

structure Sides (b : (ZMod 35)ˣ) (W : Point n) (A B : Plane 2 n) : Prop where
  raw : Side b W ((bed b W).B^2) (fun _ => 0) A
  smooth : Side b W ((bed b W).P^2) slow B

structure Squares (R : Bed) (o o' : Leaf) (L N z : ℝ) : Prop where
  raw : ∃ r, |r| ≤ eps ∧ QuadRule (R.B^2) L N o.S o'.S z r
  smooth : ∃ r, |r| ≤ √(slow o+eps)*√(slow o'+eps) ∧
    QuadRule (R.P^2) L N o.G o'.G z r

theorem sides (b : (ZMod 35)ˣ) (W : Point n) : ∃ A B, Sides b W A B := by
  obtain ⟨A,hA⟩ := raw_side b W
  obtain ⟨B,hB⟩ := smooth_side b W
  exact ⟨A,B,hA,hB⟩

lemma Sides.both (h : Sides b W A B) (hR : (bed b W).Legal)
    (hu : valid u) (hv : valid v) (ha : A.Price eps u v z) (hb : B.Price eps u v z) :
    Squares (bed b W) (leaf b W u) (leaf b W v) (upper b W u) (upper b W v) z := by
  have hB : (bed b W).B^2 ≤ 110 := by
    linarith only [hR.inner.high,hR.sum,hR.q,hR.c,sq_nonneg ((bed b W).P)]
  have hP : (bed b W).P^2 ≤ 110 := by
    linarith only [hR.inner.high,hR.sum,hR.q,hR.c,sq_nonneg ((bed b W).B)]
  refine ⟨?_,h.smooth.joint (sq_nonneg _) hP hu hv hb⟩
  simpa only [zero_add,add_zero,Real.mul_self_sqrt eps_pos.le] using!
    h.raw.joint (sq_nonneg _) hB hu hv ha

end IrisDual

end
end Linnik2.Lotus

end

/- IrisLimit -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Larch (fourPay threePay extraPay plusPay)
def four (R : Bed) (o : Leaf) (q : ℝ) (t : ℝ) :=
  let x := o.m*t
  fourPay R.D o.m o.V o.y o.w (max o.B (-0.19*o.S)+q) o.total (o.bend R (2*(o.m-x))) x

structure Limit (R : Bed) (o : Leaf) (q : ℝ) : Prop where
  cap : o.Y ≤ R.D
  a : o.Y ≤ four R o q 0
  b : o.Y ≤ four R o q 0.16
  c : o.Y ≤ four R o q 0.33
  d : o.Y ≤ four R o q 0.5
  three : o.Y ≤ threePay R.D o.m o.y (max o.B (-0.19*o.S)+q) o.total
  edge : 1/3 ≤ o.m → o.Y ≤ extraPay R.D o.m o.y (max o.B (-0.19*o.S)+q) o.total
  plus : 3/8 ≤ o.m → o.Y ≤ plusPay R.D o.m o.V o.y o.w (max o.B (-0.19*o.S)+q) o.total (o.bend R (-1/2))

variable [NeZero n]
lemma high_cost (hW : Regular W) :
    two W (centre u) ≤ max (leaf b W u).B (-0.19*(leaf b W u).S)+upper b W u := by
  rw [Madrone.two_eq (f:=centre u) b hW (Larch.mass_zero u)]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

lemma high_box (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :
    0 ≤ upper b W u ∧ upper b W u ≤ (bed b W).cover (leaf b W u).S (leaf b W u).J := by
  rw [leaf_S,leaf_J]
  have h : 0 ≤ var (centre u) := expect_nonneg fun _ _ => sq_nonneg _
  have h' := Tamarack.energy_nn (finRotate n) (centre u)
  exact ⟨le_max_left _ _,max_le (le_min (mul_nonneg (sqrt_nonneg _) h)
      (mul_nonneg (sqrt_nonneg _) h')) (le_min (quad_le _ _) (smooth_le _ _ _))⟩

lemma scan (hn : 12 ∣ n) (hW : Regular W) (hu : valid u) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (leaf b W u).Y ≤ fourPay (base W) (plain n u) (squared n u) (tilt W u)
        (tilt W (sqv u)) (two W (centre u)) (three W (centre u))
        (two W (Larch.bend u (plain n u*t))) (plain n u*t)) :
    (leaf b W u).Y ≤ four (bed b W) (leaf b W u) (upper b W u) t := by
  have hm := (Mulberry.mean_mem hu).1
  have hl := cut_le hn b hW hu (2*(plain n u-plain n u*t))
  rw [←Larch.bend_cut] at hl
  exact h.trans (mono_four ⟨mul_nonneg hm ht.1,mul_le_of_le_one_right hm ht.2⟩
    (high_cost hW) (leaf_three hW) hl)

theorem limit (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hW : Regular W) (hu : valid u) :
    Limit (bed b W) (leaf b W u) (upper b W u) := by
  have h := (Madrone.menu_eq u hW).le
  simp only [Larch.pick,le_min_iff] at h
  obtain ⟨hc,⟨ha,hb⟩,⟨hd,he⟩,h₃,h₄,h₅⟩ := h
  have hq := high_cost (b:=b) (u:=u) hW
  have ht := leaf_three (b:=b) (u:=u) hW
  have hl := cut_le hn b hW hu (-1/2)
  rw [←Larch.rise_cut] at hl
  exact ⟨hc,scan hn hW hu (by constructor <;> norm_num) ha,
    scan hn hW hu (by constructor <;> norm_num) hb,
    scan hn hW hu (by constructor <;> norm_num) hd,
    scan hn hW hu (by constructor <;> norm_num) he,
    h₃.trans (mono_three (Mulberry.mean_mem hu).1 hq ht),
    fun hp => h₄.trans (mono_extra hp hq ht),fun hp => h₅.trans (mono_plus hp hq ht hl)⟩

end IrisDual

end
end Linnik2.Lotus

end

/- IrisLeaves -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual

structure Layer (R : Bed) (o : Leaf) (q : ℝ) : Prop where
  base : Rules R o
  cuts : Iris.Faces o.m o.V o.J o.H o.K
  sq : 0 ≤ q ∧ q ≤ R.cover o.S o.J
  high : Limit R o q

structure Two (R : Bed) (o o' : Leaf) (q q' k : ℝ) : Prop where
  pair : Couple R o o' k
  witness : ∃ z : ℝ, Close R o o' z ∧ Lupin.Common R o o' z ∧ Squares R o o' q q' z

def Single := ∀ (R : Bed), R.Legal → ∀ (o : Leaf) (q : ℝ), Layer R o q →
  Lupin.duty R o ≤ Lupin.rate R

def Pair := ∀ (R : Bed), R.Legal → ∀ (o o' : Leaf) (q q' : ℝ),
    Layer R o q → Layer R o' q' → Two R o o' q q' 1.1 →
    ∀ r : ℝ, 0 ≤ r → r < Lupin.rate R → Lupin.rate R-(1-o.V)*r ≤ Lupin.duty R o →
    o'.V*r < Lupin.duty R o' → False

variable [NeZero n]
lemma layer (hn : 2520 ∣ n) (b : (ZMod 35)ˣ) (hW : Regular W) (hu : fair u) :
    Layer (bed b W) (leaf b W u) (upper b W u) :=
  ⟨rules hn b hW hu,Iris.faces hu,high_box b W u,
   limit (dvd_trans (by decide : 12 ∣ 2520) hn) b hW hu.1⟩

end IrisDual

end
end Linnik2.Lotus

end

/- IrisGrams -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
variable {X Y C L N U H : ℝ} {R : Bed} {o o' : Leaf}

def Completed (X Y z C L N : ℝ) (k : ℕ) :=
  ∃ l n, L ≤ l ∧ N ≤ n ∧
    Gram ((X+20*eps)^k) ((Y+20*eps)^k) (z^k) ((1+eps)*(C+eps)) l n

lemma filled (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : 0 ≤ C)
    (hz : z^2 ≤ (X+12*eps)*(Y+12*eps)) (k : ℕ) (hk : k ≠ 0)
    (h : Dual ((X+2*eps)^k) ((Y+2*eps)^k) (z^k) ((1+eps)*(C+eps)) L N) :
    Completed X Y z C L N k := by
  have he := eps_pos
  exact strict_gram hx hy (by positivity) hz k hk h

def width (o o' : Leaf) := √(slow o+eps)*√(slow o'+eps)

structure Four (R : Bed) (o o' : Leaf) (q t z : ℝ) : Prop where
  raw : Completed o.S o'.S (z+eps) R.C (trim o.L) (trim o'.L) 3
  smooth : Completed o.G o'.G (z+width o o') R.Q (trim o.L) (trim o'.L) 3
  sq : ∃ r, |r| ≤ eps ∧ Completed o.S o'.S (z+r) (R.B^2) (trimQ q) (trimQ t) 2
  filter : ∃ r, |r| ≤ width o o' ∧ Completed o.G o'.G (z+r) (R.P^2) (trimQ q) (trimQ t) 2

lemma width_sq (ho : 0 ≤ slow o) (ht : 0 ≤ slow o') :
    width o o' ^ 2 = (slow o+eps)*(slow o'+eps) := by
  have he := eps_pos
  rw [width,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]

lemma wall_pos (hR : R.Legal) : 0 < R.A+eps := by
  unfold Bed.A
  linarith only [eps_pos,hR.inner.corr,sq_nonneg (0.27542+R.l)]

lemma four_grams (hR : R.Legal) (hu : Crown R o) (hv : Crown R o')
    (h : Close R o o' z) (hq : Squares R o o' q t z) : Four R o o' q t z := by
  have hs : 0 ≤ o.S := hu.profile.range.2.1.1
  have ht : 0 ≤ o'.S := hv.profile.range.2.1.1
  have hj : 0 ≤ slow o := mul_nonneg (by norm_num) hu.profile.nonneg
  have hk : 0 ≤ slow o' := mul_nonneg (by norm_num) hv.profile.nonneg
  have hg : 0 ≤ o.G := add_nonneg hs hj
  have hw : 0 ≤ o'.G := add_nonneg ht hk
  have hd := projection hs (wall_pos hR) h.proj
  have raw {r : ℝ} (he : |r| ≤ eps) : (z+r)^2 ≤ (o.S+12*eps)*(o'.S+12*eps) := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at h'
    simpa only [add_zero] using shifted hs ht (le_refl (0:ℝ)) (le_refl (0:ℝ)) hd
      (C:=r) (by simpa only [zero_add,sq] using h')
  have sm {r : ℝ} (he : |r| ≤ width o o') : (z+r)^2 ≤ (o.G+12*eps)*(o'.G+12*eps) := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs,width_sq hj hk] at h'
    exact shifted hs ht hj hk hd h'
  have he := eps_pos
  have hf : 0 ≤ width o o' := by unfold width; positivity
  obtain ⟨r, hr, hr'⟩ := hq.raw
  obtain ⟨s, ht', hs'⟩ := hq.smooth
  refine ⟨filled hs ht hR.c (raw (abs_of_pos he).le) 3 (by decide) h.cube.raw,
    filled hg hw hR.q (sm (abs_of_nonneg hf).le) 3 (by decide) h.cube.smooth,?_,?_⟩
  · exact ⟨r,hr,filled hs ht (sq_nonneg _) (raw hr) 2 (by decide) hr'⟩
  exact ⟨s,ht',filled hg hw (sq_nonneg _) (sm ht') 2 (by decide) hs'⟩

end IrisDual

end
end Linnik2.Lotus

end
