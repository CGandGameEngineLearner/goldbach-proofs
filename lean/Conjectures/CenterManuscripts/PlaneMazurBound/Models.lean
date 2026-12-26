import Conjectures.CenterManuscripts.PlaneMazurBound.Disk23
import Conjectures.CenterManuscripts.PlaneMazurBound.Recurrence
import Conjectures.CenterManuscripts.PlaneMazurBound.Orbit

noncomputable section
namespace Level29
open Polynomial
def F : ℚ[X] := 1-4*X-12*X^2+2*X^3+8*X^4+8*X^5-7*X^6
def U (r δ : ℚ) : ℚ[X] := (X - C r)^2 - C δ
def R (r A B : ℚ) : ℚ[X] := C A + C B * (X - C r)
end Level29
end

noncomputable section
namespace Level31
open Polynomial
def fa : ℚ[X] := 1-6*X-5*X^2-X^3
def fb : ℚ[X] := 1-2*X-X^2+3*X^3
def F : ℚ[X] := (1-6*X-5*X^2-X^3)*(1-2*X-X^2+3*X^3)
def U (r δ : ℚ) : ℚ[X] := (X - C r)^2 - C δ
def R (r A B : ℚ) : ℚ[X] := C A + C B * (X - C r)
end Level31
end

namespace PlaneOrbit
open PlaneWard WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open Level23 (E)
open scoped Classical
variable {n m : ℕ} [Fact n.Prime]

def Boundary (n m : ℕ) : Prop :=
  n = 2*m+1 ∧ 7 ≤ m ∧ (2:ZMod n) ≠ 0 ∧ (m:ZMod n) ≠ 0 ∧
    ((m+1:ℕ):ZMod n) = -(m:ZMod n) ∧
    2*(m:ZMod n) = -1 ∧ 3*(m:ZMod n) = ((m-1:ℕ):ZMod n) ∧ 4*(m:ZMod n) = -2

def Data (m : ℕ) (z : ℕ → ℚ) (C : ℚ) (d : ℤ) : Prop :=
  z 1 = 0 ∧ z 2 = 1 ∧ z (m+1) = z m ∧
  (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → z i ≠ z j) ∧
  (∀ i : ℕ, 3 ≤ i → i ≤ m → z (i-1)*z i^2*z (i+1) = C*(1-z i)) ∧
  0 < d ∧ E (z 3) (((m:ℤ)-2)*d) ∧ E (z 4) d

theorem orbit_data {E : WeierstrassCurve ℚ} [E.IsShortNF] (hb : Boundary n m)
    (f : ZMod n →+ E.toAffine.Point) (hf : Function.Injective f) :
    ∃ (z : ℕ → ℚ) (C : ℚ) (d : ℤ), Data m z C d := by
  obtain ⟨hn,hm,h2,hm0,heq,h2m,h3m,h4m⟩ := hb
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨x,a,ha,hx,h0⟩ := integer_adapter (n := n) (by omega) (fun i => X (f i))
    (fun i j h => sub_ne_zero.mp (diff_ne f hf h))
  have he (i j) (h : Valid i j) : ((x i - x j : ℤ) : ℚ) = a * diff f i j :=
    hx i j h.1 h.2.1
  have hne (i j) (h : Valid i j) : x i - x j ≠ 0 := by
    intro e
    have ht := he i j h
    rw [e,Int.cast_zero] at ht
    exact mul_ne_zero ha (diff_ne f hf h) ht.symm
  obtain ⟨u,hu,d,hd⟩ := progression (by omega) f hf x ha he 2 (h0 2 (by decide))
  have hdpos := step_pos (by omega : 7 ≤ n) hne (by omega : 2*2+1 < n) hu hd
  let g : ZMod n →+ E.toAffine.Point :=
    ⟨⟨fun i => f (i*(m:ZMod n)*u),by simp⟩,fun i j => by simp [add_mul]⟩
  have hg : Function.Injective g := by
    intro i j heq
    exact mul_right_cancel₀ hm0 (mul_right_cancel₀ hu (hf heq))
  have pair (i : ℕ) (hi : 1 ≤ i) (hi' : i < m) :
      diff f ((i : ZMod n)*u) ((m : ZMod n)*u) ≠ 0 ∧
      padicValRat 2 (diff f ((i : ZMod n)*u) ((m : ZMod n)*u)) =
        ((i:ℤ)-1)*d - padicValRat 2 a := by
    have h := Spectrum.pair hu hi hi' (by omega)
    have e := congrArg (padicValRat 2) (he _ _ h)
    have nz := diff_ne f hf h
    rw [padicValRat.of_int,hd i m hi hi' (by omega),padicValRat.mul ha nz] at e
    simp only [nsmul_eq_mul] at nz e
    rw [Nat.cast_mul, Nat.cast_sub hi, Nat.cast_one] at e
    exact ⟨nz, by linarith only [e]⟩
  have negX (p : E.toAffine.Point) : X (-p) = X p := by
    cases p with
    | zero => rfl
    | some x y h => simp [Point.neg_some,X]
  have base : diff g 2 1 ≠ 0 ∧ padicValRat 2 (diff g 2 1) = -padicValRat 2 a := by
    have h := pair 1 le_rfl (by omega)
    change diff f (2*(m:ZMod n)*u) (1*(m:ZMod n)*u) ≠ 0 ∧
      padicValRat 2 (diff f (2*(m:ZMod n)*u) (1*(m:ZMod n)*u)) = _
    simp only [h2m,neg_mul,one_mul,diff,map_neg,negX]
    simpa [diff] using h
  have sep (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) :
      Valid (i:ZMod n) (j:ZMod n) := by
    simpa only [nsmul_eq_mul,mul_one] using
      Spectrum.pair (u := (1 : ZMod n)) one_ne_zero hi hij (by omega)
  refine ⟨normalized g,4 * (Y (g 1))^2 / diff g 2 1 ^ 3,d,?_,?_,?_,?_,?_,by omega,?_,?_⟩
  · simp [normalized,diff]
  · simpa only [normalized,Nat.cast_ofNat] using div_self base.1
  · unfold normalized diff
    rw [heq,map_neg,negX]
  · intro i j hi hij hj
    have h := diff_ne g hg (sep i j hi hij hj)
    unfold normalized
    intro e
    have ht := (div_left_inj₀ base.1).mp e
    unfold diff at h ht
    exact h (by rw [sub_left_inj.mp ht,sub_self])
  · intro i hi hm'
    have h := (sep 1 i le_rfl (by omega) hm').rev
    rw [Nat.cast_one] at h
    exact recurrence g hg base.1 h2 i (by omega) h
  · have z := pair (m-1) (by omega) (by omega)
    have h : diff g 3 1 = diff f (((m-1:ℕ):ZMod n)*u) ((m:ZMod n)*u) := by
      change diff f (3*(m:ZMod n)*u) (1*(m:ZMod n)*u) = _
      rw [h3m,one_mul]
    unfold normalized Level23.E
    rw [Nat.cast_ofNat,h,padicValRat.div z.1 base.1,z.2,base.2,show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega]
    exact ⟨div_ne_zero z.1 base.1,by push_cast; ring⟩
  · have z := pair 2 (by omega) (by omega)
    have h : diff g 4 1 = diff f ((2:ZMod n)*u) ((m:ZMod n)*u) := by
      change diff f (4*(m:ZMod n)*u) (1*(m:ZMod n)*u) = _
      rw [h4m,one_mul,neg_mul]
      simp only [diff,map_neg,negX]
    unfold normalized Level23.E
    norm_num only [Nat.cast_ofNat] at z ⊢
    rw [h,padicValRat.div z.1 base.1,z.2,base.2]
    exact ⟨div_ne_zero z.1 base.1,by ring⟩

theorem necessary (hb : Boundary n m) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (ho : addOrderOf P = n) :
    ∃ (z : ℕ → ℚ) (C : ℚ) (d : ℤ), Data m z C d := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c,hc⟩ := E.exists_variableChange_isShortNF
  let e := (Point.equivVariableChange E c).symm
  have hq : addOrderOf (e P) = n := (e.addOrderOf_eq P).trans ho
  exact orbit_data hb (orbitMap (e P) hq) (orbit_injective _ hq)

end PlaneOrbit

/- On the selected branch s has large order relative to t.
Only the leading monomial is needed to control the local parameter. -/
namespace PlaneRec
open Plane17 Plane17.Bi Level23
noncomputable section

def vpow : ℕ → Bi
  | 0 => Bi.num 1
  | n+1 => mul v (vpow n)

def lead (n : ℕ) (p q r : Bi) : Bi :=
  add (add (vpow n) (mul (vpow (n+1)) p))
    (mul u (add (mul (vpow 4) q) (mul u r)))

private theorem integral {s t : ℚ} (hs : V s 0) (ht : V t 0) (P : Bi) :
    V (value s t P) 0 := by
  induction P with
  | num n => exact .inr (zero_le_padicValRat_of_nat n)
  | u => exact hs
  | v => exact ht
  | hor p q h k => exact h.add (hs.mul k)
  | ver p q h k => exact h.add (ht.mul k)
  | add p q h k => exact h.add k
  | neg p h => exact h.neg
  | mul p q h k => exact h.mul k

private theorem eval_pow {s t : ℚ} {d : ℤ} (ht : E t d) (n : ℕ) :
    E (value s t (vpow n)) (n*d) := by
  induction n with
  | zero => simpa [vpow,value] using e1
  | succ n h =>
    exact (ht.mul h).atEq (by push_cast; ring)

theorem eval_lead {s t : ℚ} {d e : ℤ} (hd : 0 < d) (hs : E s e) (ht : E t d)
    (n : ℕ) (p q r : Bi) (h4 : 4*d ≤ e) (hn : (n:ℤ)*d < e+4*d) :
    E (value s t (lead n p q r)) (n*d) := by
  have h := integral (hs.w (by omega : 0 ≤ e)) (ht.w hd.le)
  have hp := (eval_pow (s := s) ht n).add ((eval_pow (s := s) ht (n+1)).v.mul (h p))
    (by push_cast; nlinarith)
  have hq : V (value s t (mul (vpow 4) q)) (4*d) :=
    ((eval_pow (s := s) ht 4).v.mul (h q)).w (by norm_num)
  have hr := (hs.v.mul (h r)).w (show 4*d ≤ e+0 by omega)
  exact hp.add (hs.v.mul (hq.add hr)) hn

def sqB (p : Bi) := mul p p

def quart (a b h j₀ j₁ j₂ k₀ k₁ k₂ : Bi) : Bi :=
  let j := add (mul (sqB b) (add b (mul j₂ a))) (mul (sqB a) (add (mul j₁ b) (mul j₀ a)))
  let k := add (mul k₂ (sqB b)) (mul a (add (mul k₁ b) (mul k₀ a)))
  add (sqB (sqB a)) (mul h (add (neg j) (mul h k)))

def form4 (a b h j₀ j₁ j₂ k₀ k₁ k₂ : ℚ) : ℚ :=
  a^4+h*(-(b^2*(b+j₂*a)+a^2*(j₁*b+j₀*a))+h*(k₂*b^2+a*(k₁*b+k₀*a)))

theorem eval_quart (s t : ℚ) (a b h j₀ j₁ j₂ k₀ k₁ k₂ : Bi) :
    value s t (quart a b h j₀ j₁ j₂ k₀ k₁ k₂) =
    form4 (value s t a) (value s t b) (value s t h) (value s t j₀)
      (value s t j₁) (value s t j₂) (value s t k₀) (value s t k₁) (value s t k₂) := by
  simp only [quart,sqB,value,form4]
  ring

set_option maxHeartbeats 2000000 in
theorem dehom {a b h : ℚ} (j₀ j₁ j₂ k₀ k₁ k₂ : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : form4 a b h j₀ j₁ j₂ k₀ k₁ k₂ = 0) :
    ∃ y : ℚ, y^2 = (1+j₂*(a/b)+j₁*(a/b)^2+j₀*(a/b)^3)^2 -
      4*(a/b)^4*(k₂+k₁*(a/b)+k₀*(a/b)^2) := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp [form4,ha] at he
  refine ⟨2*a^4/(h*b^3) - (1+j₂*(a/b)+j₁*(a/b)^2+j₀*(a/b)^3), ?_⟩
  rw [← sub_eq_zero]
  calc
    _ = 4*a^4*form4 a b h j₀ j₁ j₂ k₀ k₁ k₂/(h^2*b^6) := by
      unfold form4
      field_simp
      ring
    _ = 0 := by rw [he,mul_zero,zero_div]

end
end PlaneRec

/- The two numerators and the common denominator were obtained by
interpolation of normalized trace functions. The only property of this
construction used here is the polynomial identity modulo rel29.
Rational interpolation and exact division were carried out with FLINT. -/
namespace Plane29
open Plane17 Plane17.Bi PlaneRec Plane23 Level23
open Plane19.Data (body19)
noncomputable section

def numA0 : Bi := body19 [[61], [826], [6937], [39848], [166601], [526532], [1289879], [2490532], [3828619], [4704422], [4608593], [3564184], [2136773], [964872], [314145], [68974], [9289], [726], [10], [55], [16], [3]]
def numA1 : Bi := body19 [[], [], [], [], [], [], [12], [283], [2846], [15777], [48286], [44323], [301167], [1714870], [5096929], [10584806], [16509803], [19675138], [17716831], [11619712], [5093573], [1099246], [210716], [252173], [91816], [18883], [2480], [209], [12]]
private def numA2row1 : List ℕ := [0, 0, 0, 0, 0, 0, 2]
private def numA2row2 : List ℕ := [0, 0, 0, 0, 0, 0, 49]
private def numA2row3 : List ℕ := [0, 3, 5, 7, 9, 11, 578]
private def numA2row4 : List ℕ := [0, 70, 120, 150, 160, 160, 4767, 12, 12, 6, 2]
private def numA2row5 : List ℕ := [0, 1167, 1633, 1615, 1291, 1063, 30006, 411, 257, 103, 25]
private def numA2row6 : List ℕ := [0, 12338, 13248, 9554, 5004, 4248, 150903, 5414, 2390, 738, 134]
private def numA2row7 : List ℕ := [0, 93413, 70067, 30573, 4985, 14669, 622046, 41783, 13731, 3555, 643]
private def numA2row8 : List ℕ := [0, 540250, 235964, 15906, 46197, 60370, 2143065, 227912, 59176, 14014, 2370]
private def numA2row9 : List ℕ := [13, 2486559, 339199, 362266, 276336, 265019, 6240512, 972977, 202687, 41143, 6369]
private def numA2row10 : List ℕ := [404, 9356824, 1432035, 2094113, 760057, 1051434, 15404463, 3342480, 516132, 84246, 13240]
private def numA2row11 : List ℕ := [5681, 29299587, 12786222, 6459922, 640140, 3575027, 32375636, 9201995, 909045, 118933, 23083]
private def numA2row12 : List ℕ := [45822, 77177488, 55463831, 10663753, 4010068, 9544080, 58708775, 20501258, 947266, 110468, 35854]
private def numA2row13 : List ℕ := [244467, 171960643, 172436368, 5055897, 20297167, 17691157, 92937590, 37864443, 72662, 51685, 51321, 8]
private def numA2row14 : List ℕ := [942438, 324631138, 418330487, 93789446, 46430954, 18566646, 127390271, 59136452, 2746669, 3367, 68386, 49]
private def numA2row15 : List ℕ := [2796253, 518558559, 816085248, 332493491, 46879683, 1040985, 146193714, 78143943, 6975962, 62163, 82983, 302]
private def numA2row16 : List ℕ := [6662910, 698144222, 1294724363, 753917408, 49195865, 23702749, 133923287, 85472364, 11330491, 343388, 82906, 861]
private def numA2row17 : List ℕ := [13074943, 787114197, 1673886646, 1253125465, 282573108, 12981246, 94983648, 74726067, 13267742, 721339, 56949, 1116]
private def numA2row18 : List ℕ := [21560946, 736800860, 1756766435, 1589154998, 574009939, 63058174, 57870471, 50972854, 11319307, 869680, 19772, 635]
private def numA2row19 : List ℕ := [30775049, 566350467, 1485070868, 1554530733, 744230784, 164605191, 45258988, 28202081, 7099874, 663221, 968, 72]
private def numA2row20 : List ℕ := [39234578, 350324686, 999299569, 1170120438, 678658731, 209969428, 47329721, 14941046, 3493341, 343784, 2957, 58]
private def numA2row21 : List ℕ := [44548893, 164027971, 522609898, 667714615, 445063138, 169919697, 41721278, 8626365, 1536816, 137089, 828, 17]
private def numA2row22 : List ℕ := [42598478, 44638498, 197222525, 275212748, 205624383, 91845374, 25380835, 4552242, 623385, 46338, 163, 2]
private def numA2row23 : List ℕ := [31478579, 7939078, 37919914, 66880917, 58693044, 31366549, 9900448, 1693527, 189542, 11169, 28]
private def numA2row24 : List ℕ := [16173912, 15838563, 10477432, 4237523, 2029595, 3967934, 1851473, 287890, 20407, 308, 5]
private def numA2row25 : List ℕ := [4657647, 7413418, 10994865, 12003522, 7438949, 2316628, 390209, 91246, 16273, 1328]
private def numA2row26 : List ℕ := [89873, 822979, 3406764, 5183545, 3889478, 1569941, 386564, 78091, 10668, 709]
private def numA2row27 : List ℕ := [690554, 751771, 110417, 1020684, 983641, 448434, 119905, 23918, 3093, 192]
private def numA2row28 : List ℕ := [296253, 414370, 238819, 36127, 123126, 66881, 18530, 3689, 466, 29]
private def numA2row29 : List ℕ := [65674, 100079, 76094, 23213, 4067, 4770, 1361, 272, 35, 2]
private def numA2row30 : List ℕ := [8707, 13656, 11321, 4854, 853]
private def numA2row31 : List ℕ := [660, 993, 800, 337, 58]
private def numA2row32 : List ℕ := [31, 40, 31, 12, 3]
def numA2 : Bi := body19 [[], numA2row1, numA2row2, numA2row3, numA2row4, numA2row5, numA2row6, numA2row7, numA2row8, numA2row9, numA2row10, numA2row11, numA2row12, numA2row13, numA2row14, numA2row15, numA2row16, numA2row17, numA2row18, numA2row19, numA2row20, numA2row21, numA2row22, numA2row23, numA2row24, numA2row25, numA2row26, numA2row27, numA2row28, numA2row29, numA2row30, numA2row31, numA2row32]
def numA : Bi := lead 10 numA0 numA1 numA2

def numB0 : Bi := body19 [[63], [890], [7867], [48022], [215421], [737562], [1976447], [4216274], [7239967], [10067196], [11347277], [10324234], [7507263], [4291312], [1881545], [610578], [139071], [20652], [2117], [480], [247], [92], [21], [2]]
def numB1 : Bi := body19 [[], [], [], [], [], [18], [493], [6172], [47247], [247560], [943875], [2713590], [5992933], [10176432], [12913289], [10958132], [2916143], [8402107], [17270526], [19600667], [15966772], [10031923], [5002978], [1990325], [621310], [146813], [25000], [2933], [232], [13]]
private def numB2row0 : List ℕ := [0, 0, 0, 0, 0, 0, 2]
private def numB2row1 : List ℕ := [0, 0, 0, 0, 0, 0, 51]
private def numB2row2 : List ℕ := [0, 3, 5, 7, 9, 11, 624]
private def numB2row3 : List ℕ := [0, 72, 124, 156, 168, 160, 5181, 20, 12, 6, 2]
private def numB2row4 : List ℕ := [0, 1235, 1759, 1765, 1435, 955, 31964, 577, 277, 109, 27]
private def numB2row5 : List ℕ := [0, 13382, 14928, 10906, 5524, 1370, 154303, 7302, 2794, 834, 156]
private def numB2row6 : List ℕ := [0, 103005, 82563, 34503, 722, 14326, 598440, 55177, 16509, 3747, 591]
private def numB2row7 : List ℕ := [7, 598658, 292054, 5799, 113971, 103413, 1903713, 282922, 64910, 11374, 1692]
private def numB2row8 : List ℕ := [180, 2729739, 486435, 617450, 606252, 359382, 5087076, 1070925, 186529, 26239, 4081]
private def numB2row9 : List ℕ := [2473, 10020360, 1254969, 3283871, 1738139, 858617, 11719603, 3200676, 421632, 49386, 8604]
private def numB2row10 : List ℕ := [21038, 30163605, 12739518, 9986534, 2973456, 1830988, 23743366, 7956095, 777429, 76679, 16045]
private def numB2row11 : List ℕ := [127011, 75497690, 54037255, 19149605, 2443829, 4267715, 42647345, 16978700, 1149724, 94118, 26814, 5]
private def numB2row12 : List ℕ := [590052, 158831437, 160669974, 17325904, 1247501, 10030340, 68005292, 31558637, 1233997, 83077, 40787, 32]
private def numB2row13 : List ℕ := [2219715, 283395054, 374045949, 27620076, 4721148, 20359445, 96546299, 51442406, 564004, 38232, 56834, 121]
private def numB2row14 : List ℕ := [6945296, 432459457, 715292252, 161578207, 3544354, 34364346, 122682446, 74024199, 1261806, 18036, 72547, 264]
private def numB2row15 : List ℕ := [18237847, 569764880, 1155319147, 422706286, 43041759, 49517953, 139397591, 94561512, 4302225, 34227, 85092, 449]
private def numB2row16 : List ℕ := [40176040, 656251681, 1605749018, 810555295, 137526880, 60820066, 139335032, 107092183, 8034670, 57747, 90291, 708]
private def numB2row17 : List ℕ := [73943179, 672366590, 1945044909, 1261111232, 302833453, 56072893, 119350893, 106308616, 11218663, 277772, 81826, 947]
private def numB2row18 : List ℕ := [112895188, 626276905, 2069326744, 1647889563, 520851650, 18600276, 87118792, 91187511, 12380974, 519241, 59051, 894]
private def numB2row19 : List ℕ := [141122981, 540590932, 1940449937, 1829013630, 721360569, 52620284, 58450885, 67379662, 11023739, 622464, 32878, 583]
private def numB2row20 : List ℕ := [140958662, 432556935, 1603045138, 1728802987, 812551092, 128330937, 43163636, 43688043, 8120436, 548371, 14119, 278]
private def numB2row21 : List ℕ := [107314177, 310101862, 1159641005, 1390504694, 749618375, 168963338, 37528139, 25753194, 5098981, 383156, 4496, 97]
private def numB2row22 : List ℕ := [55376594, 185475981, 723655768, 947691163, 569385400, 159111657, 32636678, 14284795, 2800440, 221113, 957, 20]
private def numB2row23 : List ℕ := [10122235, 81767112, 379477301, 542184536, 356263603, 115254592, 24452337, 7537658, 1373337, 108166, 126, 3]
private def numB2row24 : List ℕ := [13217205, 17762579, 160774950, 256623693, 182713834, 65814257, 14830660, 3676139, 605682, 45877, 9]
private def numB2row25 : List ℕ := [16778996, 7705465, 51413941, 98520812, 76124957, 29824456, 7125805, 1568592, 235459, 16864]
private def numB2row26 : List ℕ := [11343059, 10592642, 10152824, 29652641, 25356318, 10678159, 2682752, 556119, 77702, 5255]
private def numB2row27 : List ℕ := [5393956, 6330945, 310588, 6448896, 6508817, 2948506, 772555, 155730, 20697, 1330]
private def numB2row28 : List ℕ := [1893467, 2524428, 1141425, 771141, 1184906, 591283, 160390, 31993, 4116, 255]
private def numB2row29 : List ℕ := [484574, 702941, 464702, 42885, 124819, 76180, 21251, 4232, 535, 32]
private def numB2row30 : List ℕ := [86503, 132392, 102747, 34638, 2036, 4761, 1360, 273, 34, 3]
private def numB2row31 : List ℕ := [10116, 15761, 13010, 5563, 974]
private def numB2row32 : List ℕ := [721, 1072, 861, 360, 63]
private def numB2row33 : List ℕ := [30, 41, 30, 13, 2]
def numB2 : Bi := body19 [numB2row0, numB2row1, numB2row2, numB2row3, numB2row4, numB2row5, numB2row6, numB2row7, numB2row8, numB2row9, numB2row10, numB2row11, numB2row12, numB2row13, numB2row14, numB2row15, numB2row16, numB2row17, numB2row18, numB2row19, numB2row20, numB2row21, numB2row22, numB2row23, numB2row24, numB2row25, numB2row26, numB2row27, numB2row28, numB2row29, numB2row30, numB2row31, numB2row32, numB2row33]
def numB : Bi := lead 9 numB0 numB1 numB2

private def denHrow4 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 18]
private def denHrow5 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 343]
private def denHrow6 : List ℕ := [0, 0, 0, 9, 21, 37, 57, 81, 3348]
private def denHrow7 : List ℕ := [0, 0, 0, 240, 500, 720, 840, 800, 22303, 200, 132, 72, 26]
private def denHrow8 : List ℕ := [0, 0, 0, 3401, 5551, 5833, 4397, 2161, 110808, 4401, 2245, 865, 183]
private def denHrow9 : List ℕ := [0, 0, 0, 30192, 35100, 21420, 3430, 6321, 423145, 41500, 15334, 3960, 624]
private def denHrow10 : List ℕ := [0, 0, 0, 188289, 129151, 97, 66150, 49184, 1261008, 224421, 56453, 10105, 1457]
private def denHrow11 : List ℕ := [0, 0, 0, 876032, 185100, 366997, 325151, 63457, 3011041, 800140, 128832, 16440, 2704]
private def denHrow12 : List ℕ := [0, 0, 0, 3154089, 802000, 1795860, 525406, 279969, 6005988, 2084721, 188937, 17209, 4369]
private def denHrow13 : List ℕ := [2, 36, 270, 8999672, 6343451, 4329541, 807422, 1191968, 10368253, 4291280, 141284, 8568, 6448]
private def denHrow14 : List ℕ := [51, 721, 4051, 20677897, 23490600, 3954456, 5712001, 1494625, 15506946, 7326721, 127050, 5256, 8945]
private def denHrow15 : List ℕ := [566, 6260, 24786, 38647832, 59737991, 10101240, 12372584, 1356257, 19349011, 10515120, 669835, 7417, 11570, 29]
private def denHrow16 : List ℕ := [3845, 30741, 75055, 59074201, 114250030, 49737025, 10950521, 7450624, 19011744, 12464061, 1352934, 23449, 12611, 112]
private def denHrow17 : List ℕ := [17498, 91272, 88032, 73995832, 170215441, 112448808, 10339589, 10738513, 13950811, 11821520, 1805893, 80256, 9776, 169]
private def denHrow18 : List ℕ := [56497, 153409, 129024, 76108449, 200644360, 171769825, 49057904, 3898016, 7908300, 8799081, 1711996, 115489, 4473, 112]
private def denHrow19 : List ℕ := [133540, 64860, 600601, 64659304, 188686541, 193250856, 82883417, 10972480, 5147893, 5318920, 1197461, 99624, 884, 29]
private def denHrow20 : List ℕ := [235109, 349440, 761592, 45713241, 142567200, 165683857, 89369000, 22286497, 5368590, 2962521, 668844, 59305]
private def denHrow21 : List ℕ := [310572, 999001, 75672, 26543816, 86950961, 110284056, 68708669, 22414064, 5322835, 1701560, 334445, 28368]
private def denHrow22 : List ℕ := [307523, 1452096, 1541251, 11550721, 42240100, 57374101, 39306736, 14862609, 3775590, 927121, 154594, 12025]
private def denHrow23 : List ℕ := [226150, 1360873, 2343186, 2521960, 15275851, 22831812, 16855273, 6984768, 1878301, 412780, 60919, 4320]
private def denHrow24 : List ℕ := [121177, 862380, 1909927, 880672, 3294400, 6389785, 5187420, 2307985, 648108, 136221, 18634, 1225]
private def denHrow25 : List ℕ := [45770, 367465, 952056, 1009313, 22460, 984276, 1002387, 485520, 141211, 29300, 3851, 240]
private def denHrow26 : List ℕ := [11541, 100896, 289405, 392592, 242731, 7344, 80402, 48961, 14688, 3061, 396, 25]
private def denHrow27 : List ℕ := [1792, 16353, 49572, 74313, 60460, 25705, 4494]
private def denHrow28 : List ℕ := [169, 1400, 4117, 6048, 4841, 2028, 351]
private def denHrow29 : List ℕ := [14, 85, 210, 281, 210, 85, 14]
def denH : Bi := body19 [[], [], [], [], denHrow4, denHrow5, denHrow6, denHrow7, denHrow8, denHrow9, denHrow10, denHrow11, denHrow12, denHrow13, denHrow14, denHrow15, denHrow16, denHrow17, denHrow18, denHrow19, denHrow20, denHrow21, denHrow22, denHrow23, denHrow24, denHrow25, denHrow26, denHrow27, denHrow28, denHrow29]
def eqn := quart numA numB denH (neg (Bi.num 15)) (neg (Bi.num 8)) (neg (Bi.num 2)) (Bi.num 58) (Bi.num 58) (Bi.num 29)

def anchor : ℕ := stripe (stripe (2^111) 182 39) 10010 108
def drift : ℕ :=
  let p := split (2^182 : ℕ) (2^10010) eqn
  let q := split (2^182 : ℕ) (2^10010) rel29
  anchor + (p.2 - p.1) / (q.1 - q.2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem equation (s t : ℚ) (h : value s t rel29 = 0) : value s t eqn = 0 := by
  refine certifyDiv eqn rel29 182 10010 (2^112-1) 39 108 anchor drift
    ?_ ?_ ?_ ?_ s t h
  all_goals decide +kernel
end
end Plane29

/- The two numerators and the common denominator were obtained by
interpolation of normalized trace functions. The only property of this
construction used here is the polynomial identity modulo rel31.
Rational interpolation and exact division were carried out with FLINT. -/
namespace Plane31
open Plane17 Plane17.Bi PlaneRec Plane23 Level23
open Plane19.Data (body19)
noncomputable section

def numA0 : Bi := body19 [[63], [882], [7653], [45416], [196261], [642420], [1638127], [3324544], [5459965], [7339352], [8109925], [7332576], [5346865], [3069610], [1341265], [426046], [92069], [11910], [481], [95]]
def numA1 : Bi := body19 [[], [], [], [], [], [], [], [], [22], [591], [7144], [52029], [256676], [917573], [2478754], [5153149], [8073384], [8480123], [2671356], [9966058], [23428107], [28829344], [23415929], [13055636], [4937433], [1209698], [174587], [11072], [368]]
private def numA2row1 : List ℕ := [0, 0, 0, 0, 0, 0, 2]
private def numA2row2 : List ℕ := [0, 0, 0, 0, 0, 0, 59]
private def numA2row3 : List ℕ := [0, 0, 0, 0, 0, 0, 838, 11, 9, 7, 5, 3]
private def numA2row4 : List ℕ := [0, 3, 7, 13, 21, 21, 8109, 320, 232, 144, 76, 28]
private def numA2row5 : List ℕ := [0, 76, 198, 336, 460, 290, 58954, 4799, 2965, 1471, 609, 191]
private def numA2row6 : List ℕ := [0, 1375, 2997, 4165, 4471, 849, 342975, 44810, 22926, 9126, 3264, 1094]
private def numA2row7 : List ℕ := [0, 15788, 27552, 29970, 23548, 9531, 1663966, 301897, 128843, 43907, 15353, 5327]
private def numA2row8 : List ℕ := [0, 130063, 171153, 136381, 68317, 105168, 6900617, 1627574, 591806, 179276, 59112, 20514, 4]
private def numA2row9 : List ℕ := [13, 821942, 744072, 380634, 59678, 532497, 24673166, 7422481, 2259403, 570503, 170791, 63473, 29]
private def numA2row10 : List ℕ := [402, 4162803, 2160175, 385333, 450748, 1845714, 76084235, 28849858, 6825836, 1271574, 366560, 164394, 74, 3]
private def numA2row11 : List ℕ := [6325, 17408686, 2696476, 2134391, 2964739, 4820119, 202617176, 94785369, 15391037, 1620211, 598699, 369593, 30, 16]
private def numA2row12 : List ℕ := [62232, 61343091, 11993996, 14014326, 10544766, 7747636, 467383459, 263273198, 22871992, 500601, 813248, 740452, 831, 45]
private def numA2row13 : List ℕ := [429739, 184465648, 100287919, 44493013, 21412841, 3797280, 932156826, 621905179, 7571401, 8151142, 1268421, 1339597, 5012, 334]
private def numA2row14 : List ℕ := [2210802, 476710427, 428227010, 70555350, 3032548, 62692303, 1591267589, 1251375880, 77551901, 21171213, 2988190, 2140488, 25921, 1151]
private def numA2row15 : List ℕ := [8776769, 1061900258, 1339933665, 82035376, 125608082, 171964866, 2295878340, 2131362433, 290341636, 28424600, 7120561, 2813787, 76818, 1682]
private def numA2row16 : List ℕ := [27501678, 2040006907, 3323971474, 927418379, 375292013, 204175569, 2797080157, 3044957474, 639586369, 7710781, 12125270, 2845912, 132055, 1103]
private def numA2row17 : List ℕ := [69057955, 3377118980, 6720577309, 3323655732, 358460006, 42738929, 2963242766, 3642473941, 1021755422, 51882621, 13042363, 2233753, 147636, 248]
private def numA2row18 : List ℕ := [140259622, 4810604619, 11203375332, 7890088009, 863579186, 449070578, 2894314293, 3701975392, 1264792931, 126449000, 7205438, 1574870, 124815, 28]
private def numA2row19 : List ℕ := [231095183, 5885130020, 15480095469, 13965587832, 4074896767, 306742201, 2655684362, 3285346535, 1270964866, 175005707, 1671392, 1231335, 93616, 13]
private def numA2row20 : List ℕ := [307758154, 6163408787, 17769365938, 19237484537, 8622860446, 1040527081, 2049191325, 2578729622, 1076490381, 178316730, 8113477, 1064806, 66965, 2]
private def numA2row21 : List ℕ := [329029827, 5490246898, 16939516651, 21039715204, 12244017085, 3157023628, 964019588, 1725500211, 777208512, 145577959, 9996400, 882725, 45040]
private def numA2row22 : List ℕ := [283308646, 4112692455, 13352787430, 18427905237, 12812865570, 4652902099, 213240262, 886314828, 464480907, 96689088, 8260959, 638788, 27699]
private def numA2row23 : List ℕ := [205970117, 2555695600, 8618807505, 12917222432, 10216240827, 4562620144, 897799231, 265306629, 213786048, 50563989, 5001850, 376479, 14830]
private def numA2row24 : List ℕ := [143925056, 1315279879, 4497467342, 7181104465, 6251764682, 3208772195, 909893102, 33271003, 65385787, 19324170, 2145621, 165944, 6335]
private def numA2row25 : List ℕ := [107843039, 584900342, 1890231275, 3128055270, 2914773195, 1645332604, 558415835, 85957508, 7354360, 4660451, 575830, 47449, 1846]
private def numA2row26 : List ℕ := [78021144, 248804415, 660891196, 1068554159, 1026718946, 612386151, 228326942, 47390077, 3213490, 463140, 67189, 6346, 265]
private def numA2row27 : List ℕ := [44952379, 105602542, 208551965, 298351362, 277660767, 166210854, 63586027, 14366564, 1544619, 36118, 2959, 72]
private def numA2row28 : List ℕ := [18185968, 38772889, 61193904, 72987001, 61296046, 34631263, 12724494, 2776595, 285110, 4965, 380, 9]
private def numA2row29 : List ℕ := [4739003, 10037428, 14381787, 15020850, 11277869, 5864568, 2017923, 415068, 39303, 264, 17]
private def numA2row30 : List ℕ := [716926, 1536533, 2126280, 2070529, 1437110, 695067, 224016, 43337, 3806]
private def numA2row31 : List ℕ := [49695, 109476, 150019, 140816, 92909, 42530, 12981, 2386, 201]
private def numA2row32 : List ℕ := [599, 548, 319, 108, 15]
def numA2 : Bi := body19 [[], numA2row1, numA2row2, numA2row3, numA2row4, numA2row5, numA2row6, numA2row7, numA2row8, numA2row9, numA2row10, numA2row11, numA2row12, numA2row13, numA2row14, numA2row15, numA2row16, numA2row17, numA2row18, numA2row19, numA2row20, numA2row21, numA2row22, numA2row23, numA2row24, numA2row25, numA2row26, numA2row27, numA2row28, numA2row29, numA2row30, numA2row31, numA2row32]
def numA : Bi := lead 12 numA0 numA1 numA2

def numB0 : Bi := body19 [[63], [886], [7763], [46802], [206897], [698204], [1851085], [3940692], [6850815], [9843580], [11764885], [11695656], [9605385], [6431620], [3444079], [1437414], [451693], [101904], [15605], [1638], [127], [9]]
def numB1 : Bi := body19 [[], [], [], [], [], [], [], [16], [387], [3946], [20857], [43148], [175662], [1836821], [8165344], [24196289], [52823850], [88172503], [114034046], [114326117], [88145870], [51540861], [22491494], [7281935], [1819446], [395851], [80662], [13373], [1416], [24]]
private def numB2row0 : List ℕ := [0, 0, 0, 0, 0, 0, 2]
private def numB2row1 : List ℕ := [0, 0, 0, 0, 0, 0, 59]
private def numB2row2 : List ℕ := [0, 0, 0, 0, 0, 0, 836, 11, 9, 7, 5, 3]
private def numB2row3 : List ℕ := [0, 3, 7, 13, 21, 31, 7891, 340, 232, 144, 76, 28]
private def numB2row4 : List ℕ := [0, 76, 198, 336, 460, 580, 53950, 5307, 2959, 1471, 615, 189]
private def numB2row5 : List ℕ := [0, 1373, 3011, 4161, 4457, 4889, 280359, 50316, 21986, 8530, 2926, 818]
private def numB2row6 : List ℕ := [0, 15638, 27780, 29156, 21886, 24058, 1134744, 327369, 106321, 31113, 9165, 2417]
private def numB2row7 : List ℕ := [0, 126101, 171571, 116559, 37067, 85833, 3602141, 1566142, 342080, 66576, 17672, 4560]
private def numB2row8 : List ℕ := [0, 763326, 726094, 153144, 205733, 324786, 8778150, 5721699, 628567, 20161, 12899, 3227, 16]
private def numB2row9 : List ℕ := [43, 3587143, 1976531, 1175188, 1636098, 1573343, 14812071, 16107820, 224353, 412173, 27367, 13189, 135, 3]
private def numB2row10 : List ℕ := [1398, 13318608, 2144980, 9132647, 5180071, 7135752, 8189308, 33914465, 6177598, 1598840, 69560, 68784, 638, 16]
private def numB2row11 : List ℕ := [21753, 39216897, 8546292, 35375264, 5907528, 24172129, 51321188, 46293052, 24593263, 3059793, 68350, 207945, 2221, 55]
private def numB2row12 : List ℕ := [211282, 90229832, 52670925, 91708877, 19559956, 55536588, 241692899, 4890211, 61122212, 1837968, 645393, 508020, 5720, 114]
private def numB2row13 : List ℕ := [1441265, 153239973, 142199594, 172567586, 115012619, 71063185, 654581828, 190412981, 104181051, 7850002, 1460072, 1074047, 8837, 86]
private def numB2row14 : List ℕ := [7349142, 151399600, 182116411, 270758617, 303796510, 16169281, 1304200129, 661032338, 105466254, 29495361, 1073161, 1921386, 3955, 867]
private def numB2row15 : List ℕ := [29052075, 89929236, 189703447, 526602212, 540713373, 288087474, 2019131192, 1435347489, 12383732, 53194444, 2500505, 2710413, 49690, 1388]
private def numB2row16 : List ℕ := [91007862, 808755479, 1655292536, 1503280231, 829983910, 675980507, 2487676347, 2318854438, 287998867, 52909639, 8340098, 2856884, 103701, 835]
private def numB2row17 : List ℕ := [228816555, 2162901786, 4888588391, 4222738152, 1578085847, 984746582, 2520433946, 2945229945, 639935452, 10513974, 11297887, 2297015, 121440, 62]
private def numB2row18 : List ℕ := [464643330, 4035538455, 9841578532, 9442363383, 3698799772, 1278026709, 2208676023, 3057010268, 899425107, 56081268, 7894084, 1612190, 103139, 130]
private def numB2row19 : List ℕ := [762572609, 5945821632, 15220172305, 16405491140, 7778877165, 2108374088, 1675493042, 2689361607, 955894050, 107740845, 899327, 1193335, 76818, 59]
private def numB2row20 : List ℕ := [1006613506, 7195602823, 18890656946, 22456944105, 12799909552, 3867484215, 844605189, 2027394070, 826048537, 122508566, 4769921, 959472, 54439, 16]
private def numB2row21 : List ℕ := [1057247061, 7227456802, 19171008951, 24568809186, 16223640893, 5892293042, 261382117, 1239517457, 591188910, 104531325, 6885900, 753973, 36292, 3]
private def numB2row22 : List ℕ := [868732386, 5993920967, 15981463536, 21650094411, 15988999664, 6815279425, 1220483378, 507702586, 337471043, 69706516, 5920393, 526602, 22153]
private def numB2row23 : List ℕ := [546521543, 4047991200, 10877048503, 15351775454, 12328232045, 5946609804, 1555196525, 20885819, 137799340, 35011687, 3539568, 299957, 11724]
private def numB2row24 : List ℕ := [258608494, 2194500529, 5965460640, 8673835997, 7407090656, 3916390565, 1243807360, 157724089, 27909835, 11814800, 1404125, 125004, 4865]
private def numB2row25 : List ℕ := [94295727, 953115256, 2604829009, 3847740134, 3421220875, 1927123332, 686021527, 133460524, 6905863, 1813463, 287712, 31145, 1304]
private def numB2row26 : List ℕ := [31186068, 341062899, 908378444, 1328147947, 1196467788, 695678451, 262740484, 59995445, 7077724, 317147, 11016, 2022, 131]
private def numB2row27 : List ℕ := [11582855, 105938448, 260633403, 361608266, 317069263, 182479914, 69146465, 16340616, 2205503, 175314, 15825, 684, 17]
private def numB2row28 : List ℕ := [3913788, 28265309, 62877514, 80173861, 65722454, 35754525, 12819952, 2833105, 337746, 19275, 1416, 33]
private def numB2row29 : List ℕ := [729293, 5454002, 11627849, 13911972, 10646943, 5404970, 1800225, 363230, 36459, 1052, 57]
private def numB2row30 : List ℕ := [11021, 508009, 1229982, 1477755, 1089010, 521565, 161404, 29597, 2476, 9]
private def numB2row31 : List ℕ := [29762, 19595, 18291, 42328, 34757, 16154, 4545, 724, 51]
private def numB2row32 : List ℕ := [4787, 8270, 9019, 7020, 4111, 1774, 529, 96, 9]
def numB2 : Bi := body19 [numB2row0, numB2row1, numB2row2, numB2row3, numB2row4, numB2row5, numB2row6, numB2row7, numB2row8, numB2row9, numB2row10, numB2row11, numB2row12, numB2row13, numB2row14, numB2row15, numB2row16, numB2row17, numB2row18, numB2row19, numB2row20, numB2row21, numB2row22, numB2row23, numB2row24, numB2row25, numB2row26, numB2row27, numB2row28, numB2row29, numB2row30, numB2row31, numB2row32, [25, 8]]
def numB : Bi := lead 11 numB0 numB1 numB2

private def denHrow4 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 18]
private def denHrow5 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 451]
private def denHrow6 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 5670, 101, 89, 73, 53, 29]
private def denHrow7 : List ℕ := [0, 0, 0, 9, 31, 73, 141, 241, 47071, 3000, 2200, 1440, 780, 280]
private def denHrow8 : List ℕ := [0, 0, 0, 272, 870, 1728, 2660, 3360, 283860, 40101, 23365, 11665, 4707, 1429]
private def denHrow9 : List ℕ := [0, 0, 0, 4377, 11481, 17893, 20231, 16961, 1309231, 319300, 140206, 51336, 16614, 5040]
private def denHrow10 : List ℕ := [0, 0, 0, 44272, 90170, 99996, 67116, 17584, 4800942, 1724821, 536075, 138145, 39807, 14029]
private def denHrow11 : List ℕ := [0, 0, 0, 315849, 457381, 276361, 24010, 172944, 14481847, 6881840, 1374780, 218712, 70070, 33096]
private def denHrow12 : List ℕ := [0, 0, 0, 1689360, 1461450, 126685, 1068705, 708417, 36803106, 21581841, 2214477, 74665, 100257, 69189]
private def denHrow13 : List ℕ := [0, 0, 0, 7032241, 2065951, 4355844, 3949904, 220256, 79288669, 55354060, 816266, 643513, 156962, 130676, 271, 33]
private def denHrow14 : List ℕ := [0, 0, 0, 23347200, 6092401, 18609757, 4511347, 5481936, 143479386, 118097241, 8002896, 1953768, 356539, 216469, 2430, 128]
private def denHrow15 : List ℕ := [2, 44, 396, 62859073, 49994010, 41056272, 13959331, 16884961, 215548777, 209593940, 30926567, 2627137, 830076, 289968, 8101, 193]
private def denHrow16 : List ℕ := [55, 969, 6733, 138809984, 181347571, 32648809, 70319368, 15408864, 270330552, 307829401, 69306028, 156528, 1394485, 293161, 14340, 128]
private def denHrow17 : List ℕ := [664, 9384, 48006, 253345617, 453876420, 103507369, 138024671, 31792800, 296242993, 375260920, 111759121, 6659784, 1478256, 226800, 16141, 33]
private def denHrow18 : List ℕ := [4931, 52421, 180181, 384104296, 863198481, 471979368, 105401366, 118116737, 307171170, 387883641, 139123534, 15055129, 789153, 158565, 13680]
private def denHrow19 : List ℕ := [24710, 183640, 339150, 485248777, 1295701670, 1054914313, 154629636, 153822304, 307795213, 351992060, 140633747, 20409192, 233013, 126980, 10321]
private def denHrow20 : List ℕ := [88559, 400957, 64345, 511063304, 1563509821, 1632826740, 616853721, 39494161, 265379238, 285119821, 120262428, 20646721, 964210, 113989, 7440]
private def denHrow21 : List ℕ := [234508, 448600, 1175815, 446825609, 1529595350, 1903909861, 1046816722, 196151985, 155888011, 198570920, 88091081, 16859952, 1171951, 97188, 5041]
private def denHrow22 : List ℕ := [467557, 198164, 2606286, 320677960, 1213707111, 1725917244, 1185734691, 394684640, 19816758, 107753821, 53653600, 11259841, 967330, 71653, 3120]
private def denHrow23 : List ℕ := [708536, 1769425, 1842997, 186178537, 775191570, 1227580369, 983034304, 428306545, 70338456, 36795940, 25345453, 5947824, 588095, 42756, 1681]
private def denHrow24 : List ℕ := [817805, 3535736, 2146357, 88165040, 393893231, 681933672, 611881537, 314643216, 85396843, 437661, 8156368, 2313577, 254696, 19013, 720]
private def denHrow25 : List ℕ := [715536, 4234665, 6525684, 37890497, 159547420, 293117749, 285929714, 164249425, 55289646, 7772461, 1189145, 582120, 70071, 5488, 211]
private def denHrow26 : List ℕ := [468819, 3420240, 7563403, 18310520, 54688531, 98257056, 99961401, 61342032, 23035501, 4672640, 239647, 70201, 9126, 757, 30]
private def denHrow27 : List ℕ := [225116, 1905605, 5193594, 9645649, 18134700, 27379117, 26844314, 16608305, 6447168, 1447921, 144342]
private def denHrow28 : List ℕ := [76525, 721564, 2251765, 4112448, 5923081, 6989232, 6013225, 3485344, 1300249, 283580, 27589]
private def denHrow29 : List ℕ := [17416, 177457, 605016, 1147249, 1520220, 1534729, 1151836, 606817, 211500, 43821, 4092]
private def denHrow30 : List ℕ := [2389, 25896, 93277, 182232, 235951, 221364, 151971, 73840, 24031, 4700, 419]
private def denHrow31 : List ℕ := [136, 1753, 6708, 13409, 17160, 15445, 10010, 4577, 1404, 261, 22]
def denH : Bi := body19 [[], [], [], [], denHrow4, denHrow5, denHrow6, denHrow7, denHrow8, denHrow9, denHrow10, denHrow11, denHrow12, denHrow13, denHrow14, denHrow15, denHrow16, denHrow17, denHrow18, denHrow19, denHrow20, denHrow21, denHrow22, denHrow23, denHrow24, denHrow25, denHrow26, denHrow27, denHrow28, denHrow29, denHrow30, denHrow31, [8, 25, 24, 9]]
def eqn := quart numA numB denH (neg (Bi.num 11)) (neg (Bi.num 5)) (neg (Bi.num 4)) (Bi.num 31) (Bi.num 31) (Bi.num 31)

def anchor : ℕ := stripe (stripe (2^120) 196 45) 12348 108
def drift : ℕ :=
  let p := split (2^196 : ℕ) (2^12348) eqn
  let q := split (2^196 : ℕ) (2^12348) rel31
  anchor + (p.1 - p.2) / (q.2 - q.1)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem equation (s t : ℚ) (h : value s t rel31 = 0) : value s t eqn = 0 := by
  refine certifyDiv eqn rel31 196 12348 (2^121-1) 45 108 anchor drift
    ?_ ?_ ?_ ?_ s t h
  all_goals decide +kernel
end
end Plane31

/- The two numerators and the common denominator were obtained by
interpolation of normalized trace functions. The only property of this
construction used here is the polynomial identity modulo rel37.
Rational interpolation and exact division were carried out with FLINT. -/
namespace Plane37
open Plane17 Plane17.Bi PlaneRec Plane23 Level23
open Plane19.Data (body19)
noncomputable section

def numA0 : Bi := body19 [[83], [1566], [18439], [149396], [880879], [3896606], [13125149], [33715486], [64999139], [89124520], [71102851], [13156207], [138863516], [235875083], [247893420], [183542085], [98467648], [38037901], [10274320], [1834735], [197442], [12227], [850], [7]]
def numA1 : Bi := body19 [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [6], [205], [3212], [31423], [220846], [1252331], [6256270], [28082033], [108389492], [340399887], [835875890], [1555172599], [2095569784], [1818114875], [487785478], [1228704416], [2246014267], [2111003676], [1307660365], [557296748], [161587283], [30408476], [3387309], [197454], [9243], [60]]
private def numA2row1 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
private def numA2row2 : List ℕ := [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 66]
private def numA2row3 : List ℕ := [0, 0, 0, 0, 0, 0, 103, 91, 79, 67, 55, 43, 31, 1081]
private def numA2row4 : List ℕ := [0, 0, 0, 0, 0, 0, 2526, 1880, 1326, 864, 480, 246, 42, 10504]
private def numA2row5 : List ℕ := [0, 0, 0, 0, 0, 0, 39723, 23015, 11141, 3247, 1820, 2604, 3674, 64797, 58, 30, 20, 8, 2]
private def numA2row6 : List ℕ := [0, 0, 0, 0, 0, 11, 439262, 167454, 17174, 52575, 77273, 45859, 36023, 227006, 2461, 1165, 591, 187, 37]
private def numA2row7 : List ℕ := [0, 0, 0, 0, 21, 404, 3580829, 504409, 658808, 860990, 709340, 175808, 69038, 125490, 45788, 18758, 7534, 1918, 300]
private def numA2row8 : List ℕ := [0, 3, 15, 47, 740, 8409, 21821302, 3521131, 8045419, 5653109, 2711789, 1269694, 950104, 8345411, 460455, 146293, 41787, 5551, 66]
private def numA2row9 : List ℕ := [0, 108, 684, 2008, 13263, 118212, 96652815, 56809470, 47001844, 13883426, 2966313, 17996109, 7525289, 71075794, 2358842, 348010, 19965, 45963, 10429]
private def numA2row10 : List ℕ := [0, 2793, 15801, 40579, 158666, 1230935, 266008676, 389904989, 120097771, 68314258, 81834436, 94982618, 18037910, 399922501, 954967, 3334352, 1581814, 457498, 65730]
private def numA2row11 : List ℕ := [0, 45692, 226422, 487668, 1526699, 9779724, 30444866, 1602627826, 382278075, 790401509, 357687463, 244275147, 43606158, 1716943510, 74518841, 35960787, 9922535, 1999641, 250043, 4]
private def numA2row12 : List ℕ := [0, 528313, 2223633, 3703269, 13099390, 60303313, 5327138837, 2987663361, 5465787328, 3435421612, 217154838, 69348316, 407398717, 5917374119, 598183110, 177277754, 35031012, 5785700, 721698, 25]
private def numA2row13 : List ℕ := [0, 4565244, 15567082, 16509112, 98863569, 299433458, 36853386512, 11027449029, 28994043839, 6129860457, 5032721340, 1392395620, 1005842916, 17002347036, 2795667101, 575092367, 83906687, 12581653, 1738675, 72]
private def numA2row14 : List ℕ := [12, 30406061, 77423599, 17773915, 611575512, 1291520681, 167940791599, 127844551824, 93762760186, 16504681087, 28400629413, 1997639539, 55460536, 42288055435, 9579799178, 1363119238, 141169200, 21926370, 3684614, 123, 2]
private def numA2row15 : List ℕ := [523, 158351628, 252409980, 317916415, 2926802107, 5295084700, 597578650694, 670389850715, 165338195523, 159780404600, 77947271674, 15655250187, 6308127941, 93787743906, 26502126897, 2416792627, 144814131, 32194081, 7097723, 221, 25]
private def numA2row16 : List ℕ := [10758, 643623069, 317265511, 2650629482, 10386964798, 21003766249, 1756115754177, 2531376675108, 118379004945, 611669747035, 88072617723, 93285393148, 13254033582, 187325027843, 62476739458, 2905664484, 23044929, 43592196, 12717186, 3010, 122]
private def numA2row17 : List ℕ := [139765, 1982910960, 1854007245, 11450279179, 25766517495, 74570669274, 4371213623758, 7617793910253, 2077684535890, 1459273091034, 201123741161, 256397450201, 10443760982, 332868013752, 128890806497, 664849211, 485311204, 66578207, 21423473, 9332, 1490]
private def numA2row18 : List ℕ := [1284896, 4144007535, 14342691346, 30011150592, 37988272702, 215932537807, 9336790863739, 19029209353976, 8863964276143, 1996453466171, 1242144953578, 383624824228, 118732350337, 513291091631, 233773011008, 8163287049, 1180404573, 131377418, 32954652, 170871, 6807]
private def numA2row19 : List ℕ := [8895501, 2630545796, 53866855375, 35108420661, 8155413173, 477018669692, 17257498129794, 40267158792351, 25762981277010, 420486796059, 3200702365709, 85741558457, 310954601802, 670787897716, 369189533977, 27762281686, 1556196066, 268417043, 42569953, 633448, 10560]
private def numA2row20 : List ℕ := [48187786, 22154807350, 127050106112, 74525887113, 75437450873, 761885662827, 27835903667695, 73034709074728, 58504362940817, 10948138392068, 4889532671298, 1094842386953, 414052174535, 740356736317, 501337490624, 58259087333, 604924821, 435980284, 42603596, 1174141, 7143]
private def numA2row21 : List ℕ := [209508269, 122253114137, 152451645405, 478646739878, 12583435175, 851288857848, 39601513122960, 114519009709165, 108963964609674, 35422302338311, 2995570919171, 2972332994950, 121691313032, 727680684950, 584084241217, 91569435356, 2199444159, 499790047, 32865463, 1371420, 1796]
private def numA2row22 : List ℕ := [744084764, 393240509350, 185892179769, 1186796556839, 927495736388, 872649332037, 50190939062331, 156476261842276, 170534216489487, 75548588687846, 6687849507671, 4067756021681, 655664502924, 729006953097, 595808232958, 114966125779, 5923100866, 372581370, 22411384, 1217103]
private def numA2row23 : List ℕ := [2186314631, 950351450081, 1538490225698, 1441444101968, 3284947309117, 1993882439578, 56617709512514, 187656365371767, 227783544014732, 124306334669809, 25643772612654, 2203565804050, 1438787113979, 810322247820, 555453712033, 121279481318, 8837891731, 125439471, 17250415, 977102, 4]
private def numA2row24 : List ℕ := [5364970958, 1848300494492, 4691296418915, 750479513560, 6112536829128, 5852185242461, 55413109874197, 198141412132062, 262563129757971, 166806418277138, 49560612757159, 3535085708922, 1423351656514, 881998685925, 490688424602, 112756781729, 9977100532, 107562297, 15821388, 763901, 3]
private def numA2row25 : List ℕ := [11070382001, 2975768199281, 9927703936676, 7901375140165, 5538275781429, 11722928561768, 44294705276520, 183074818554917, 262766282462148, 187673231624997, 69614993435262, 11388271609053, 257228704799, 776483137346, 406179540461, 95011110634, 9458389045, 251407748, 15076057, 577258]
private def numA2row26 : List ℕ := [19276998012, 4020044348890, 16308182044755, 20749714426006, 3513064020529, 14188167461601, 25987927326513, 145351953202666, 227961190903761, 179492921946950, 77747319278171, 17848419444328, 1536625762767, 448556727531, 296987937268, 72184666631, 7813441580, 295120069, 13531470, 417075]
private def numA2row27 : List ℕ := [28260164433, 4586002835567, 21657946724822, 36093306229171, 22207809656896, 6251652284518, 9654185050484, 96705199710093, 169741029923752, 146335793990213, 71437422565226, 20101160611653, 2983936598184, 36502692512, 175584279573, 47864383346, 5611506225, 260010774, 10866363, 283388]
private def numA2row28 : List ℕ := [34442856914, 4427517126046, 23679391929807, 47547868777164, 44087276254259, 12864762040740, 4789132783547, 53562461327688, 107019449991887, 101101525969446, 54583629781197, 17727395185996, 3415429360065, 265375142070, 70881728414, 26267259881, 3411226792, 182415405, 7512630, 176161]
private def numA2row29 : List ℕ := [33933574751, 3616242688739, 21487599937006, 49657299602661, 58255794996486, 34153289581863, 12066325384484, 27266417205737, 57053791074328, 58705806314941, 34635212494974, 12564116501891, 2853891830034, 359379229409, 6154781177, 10933203748, 1673038439, 100348190, 4254525, 95382]
private def numA2row30 : List ℕ := [25743052734, 2495716474822, 16226705724401, 41909627510734, 57745172550075, 45524694330702, 22363910326269, 17197848150374, 26994478460895, 28737229997504, 18194908813597, 7198143360566, 1834208499877, 288386554392, 17129080279, 2803207917, 613437902, 40657107, 1821912, 41167]
private def numA2row31 : List ℕ := [14106161865, 1455123271671, 10195023269176, 28805696239585, 44709903289190, 42182881338905, 25987726237530, 14535912679957, 13023465415220, 12338563476367, 7993130543038, 3348828861641, 922343223404, 164337176827, 15646706046, 4370758, 147466399, 10684768, 513423, 12116]
private def numA2row32 : List ℕ := [6008993602, 717060291290, 5321568828679, 16157472622264, 27472073078419, 29331187461222, 21086775843703, 11814320949656, 7167464608621, 5101435975642, 3066701118713, 1293334365220, 369343363029, 70045085852, 7880955805, 336363186, 17220604, 1345327, 70096, 1761]
private def numA2row33 : List ℕ := [4756632287, 295022391699, 2300568992826, 7389654758093, 13471799254394, 15724800314759, 12599297142896, 7562236401927, 4013458470716, 2181175509183, 1107003240736, 437510550337, 122864533036, 23428685443, 2744118504, 149518281, 4477, 3493, 151, 6]
private def numA2row34 : List ℕ := [7071263252, 93653678474, 812428793761, 2742278148868, 5273179528609, 6565431174572, 5676930454693, 3639910136442, 1903032270245, 899413737778, 386950558451, 136989794092, 36136881911, 6622876082, 753509073, 40108536, 3517, 1460, 9]
private def numA2row35 : List ℕ := [7794852179, 14804011827, 221265514394, 809395451143, 1634000552094, 2135201479875, 1946684528232, 1311022009287, 696080683128, 312149342505, 121260729126, 38903367177, 9534410234, 1654559455, 180379778, 9259385, 1733, 193]
private def numA2row36 : List ℕ := [5610797776, 6028961965, 36907600719, 177071695148, 387451717135, 531455793242, 504741252667, 351893375372, 189889581341, 83468100358, 30645275333, 9169675090, 2107858809, 346256368, 36022521, 1774220, 728, 16]
private def numA2row37 : List ℕ := [2680583437, 5757737466, 1646835123, 22201688693, 63062637084, 94868879645, 94723091270, 68157544743, 37315210892, 16258253145, 5774542356, 1647881445, 360225624, 56381055, 5608720, 265077, 137]
private def numA2row38 : List ℕ := [844927484, 2245036697, 3097969228, 930416841, 4632466265, 9983156704, 11249536519, 8541173116, 4775127681, 2075526974, 722174603, 199598190, 42026999, 6324516, 605251, 27596, 8]
private def numA2row39 : List ℕ := [168604473, 495345798, 877277865, 938700068, 483399077, 169369135, 537037386, 506298733, 302708830, 132929365, 45681466, 12366909, 2535760, 370331, 34350, 1521]
private def numA2row40 : List ℕ := [19455164, 59977413, 115775628, 148952383, 130144492, 76007823, 27679092, 4820705, 485153, 519758, 182317, 50548, 10401, 1504, 139, 6]
private def numA2row41 : List ℕ := [1113407, 3392806, 6490053, 8301906, 7259089, 4307256, 1667665, 384664, 43167, 1870, 383, 28]
private def numA2row42 : List ℕ := [43666, 120099, 214592, 261205, 219658, 126017, 47112, 10291, 958, 14]
private def numA2row43 : List ℕ := [271, 720, 1261, 1512, 1261, 720, 271, 60, 7]
def numA2 : Bi := body19 [[], numA2row1, numA2row2, numA2row3, numA2row4, numA2row5, numA2row6, numA2row7, numA2row8, numA2row9, numA2row10, numA2row11, numA2row12, numA2row13, numA2row14, numA2row15, numA2row16, numA2row17, numA2row18, numA2row19, numA2row20, numA2row21, numA2row22, numA2row23, numA2row24, numA2row25, numA2row26, numA2row27, numA2row28, numA2row29, numA2row30, numA2row31, numA2row32, numA2row33, numA2row34, numA2row35, numA2row36, numA2row37, numA2row38, numA2row39, numA2row40, numA2row41, numA2row42, numA2row43]
def numA : Bi := lead 19 numA0 numA1 numA2

def numB0 : Bi := body19 [[91], [1906], [25213], [233296], [1603801], [8495104], [35502879], [118951008], [322963697], [715534714], [1298606741], [1932877974], [2356131603], [2342506046], [1886027161], [1216514284], [618993527], [243128686], [71497755], [15066124], [2132943], [185426], [9683], [490], [24]]
def numB1 : Bi := body19 [[], [], [], [], [], [], [], [], [], [], [], [], [], [7], [240], [4535], [53598], [441341], [2657728], [11902397], [39097124], [87209137], [86776024], [233712036], [1425178123], [4067628446], [8087854191], [12193734526], [14346031989], [13283941188], [9657426167], [5452555820], [2344308413], [744200654], [166236255], [24134004], [1962847], [66002], [1805], [241]]
private def numB2row0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
private def numB2row1 : List ℕ := [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 74]
private def numB2row2 : List ℕ := [0, 0, 0, 0, 0, 0, 111, 99, 87, 75, 63, 51, 39, 1351]
private def numB2row3 : List ℕ := [0, 0, 0, 0, 0, 0, 2940, 2246, 1644, 1134, 716, 390, 156, 16250]
private def numB2row4 : List ℕ := [0, 0, 0, 0, 0, 0, 50811, 31543, 17465, 7809, 1693, 1304, 2518, 146285, 80, 40, 20, 8, 2]
private def numB2row5 : List ℕ := [0, 0, 0, 0, 0, 0, 637964, 295832, 93630, 9967, 52409, 49671, 39845, 1053792, 3173, 1471, 651, 219, 45]
private def numB2row6 : List ℕ := [0, 0, 0, 0, 0, 60, 6201669, 1830767, 136662, 754812, 774722, 443644, 267208, 6312651, 60924, 25212, 9612, 2676, 450]
private def numB2row7 : List ℕ := [0, 3, 15, 57, 69, 2871, 48579752, 5712128, 7550685, 8272775, 5785995, 1984111, 956827, 32119916, 733407, 263363, 85203, 19819, 2861]
private def numB2row8 : List ℕ := [0, 116, 740, 2632, 2650, 64688, 315144647, 21163838, 78291242, 53919116, 27276980, 2178032, 1074762, 140467111, 6164742, 1881426, 515874, 102798, 13638]
private def numB2row9 : List ℕ := [0, 3231, 18579, 58089, 43811, 911927, 1726823232, 444394041, 514376247, 234754397, 77449797, 33247012, 6430178, 532393410, 38725857, 9912821, 2328229, 412045, 52169]
private def numB2row10 : List ℕ := [0, 57472, 294208, 795642, 357230, 9034634, 8111680079, 3663238822, 2449184572, 628572450, 54699006, 274009137, 30734991, 1763254899, 191290982, 40621182, 8256310, 1322874, 164874]
private def numB2row11 : List ℕ := [0, 734009, 3291757, 7523591, 563071, 67395581, 33042555622, 21435248359, 8582556921, 276732115, 650569898, 1232582878, 266795, 5148568584, 771990539, 133404757, 23400431, 3451795, 442745, 17]
private def numB2row12 : List ℕ := [0, 7166976, 27603138, 51508390, 20982099, 399041174, 117771021869, 99827857756, 20153816996, 6972504209, 3588592763, 3864439261, 574058144, 13378670179, 2614698730, 353935610, 52977744, 7441054, 1039774, 88]
private def numB2row13 : List ℕ := [0, 55651483, 179348201, 258069845, 283880094, 1967494077, 369894754944, 387435591325, 13458312845, 42047101030, 9246767122, 8941322284, 3290011263, 31236402268, 7577172155, 751227727, 94502749, 13555103, 2190001, 211, 2]
private def numB2row14 : List ℕ := [61, 352967482, 918110918, 910148488, 2130380151, 8444791458, 1029482450335, 1283794224474, 148036992675, 148255202659, 5612918535, 15756926559, 11349394334, 66086359885, 19096140040, 1221352110, 126449626, 21578828, 4219092, 133, 33]
private def numB2row15 : List ℕ := [2610, 1863849839, 3706719373, 1833116339, 11234910398, 32600111553, 2550508682198, 3685557493771, 938914149448, 356193449294, 59775527907, 24752489832, 28235496011, 127228621458, 42450240387, 1261293587, 104254887, 31884223, 7526889, 4596, 220]
private def numB2row16 : List ℕ := [53797, 8310753604, 11526671808, 1482520895, 44553463935, 114401495184, 5647172643017, 9255126063078, 3580338310419, 512407193049, 307287443236, 55720191813, 54565841110, 222350996503, 84068144602, 319188605, 16149481, 48105678, 12450062, 26793, 837]
private def numB2row17 : List ℕ := [698998, 31626115555, 25191237921, 29682602492, 135666069182, 360765585625, 11219515559160, 20464908760203, 10502078825304, 124562304573, 873637465749, 186298446420, 90155394385, 350183800928, 148896027379, 5494661204, 207616258, 79520611, 18855911, 101254, 2638]
private def numB2row18 : List ℕ := [6426573, 103547238188, 22547117360, 137438926161, 314191234675, 999132430174, 20091858420297, 40041333896690, 25393404023565, 3432919408214, 1657075050962, 571184551447, 152624307974, 493847265011, 235397477916, 16480465725, 268181373, 137105108, 25354302, 291937, 5417]
private def numB2row19 : List ℕ := [44488198, 293481233845, 102542175712, 402816419222, 523070021770, 2372003525933, 32596236040854, 69599063472283, 52148730783812, 12619794533785, 1851016205909, 1343434078080, 304717307031, 625915974116, 330572778021, 34146155814, 211046127, 215309219, 28760797, 602436, 6220]
private def numB2row20 : List ℕ := [240935489, 723381419866, 654604955709, 795179953969, 502102507969, 4720939508164, 48130249353947, 107861259596418, 92415224154307, 31244382960182, 377863813677, 2337137203255, 639104379374, 730201035619, 411308084938, 55944564049, 1614638750, 269493660, 26433106, 864763, 3681]
private def numB2row21 : List ℕ := [1047190522, 1555851824491, 2253692226752, 824789435746, 141900672797, 7704252842517, 64792906635998, 149548807826165, 142715062855824, 60741410750609, 7377405626224, 2808115727778, 1165048337039, 818763621860, 456446538635, 75666111558, 3819743539, 237414767, 20247353, 908672, 920]
private def numB2row22 : List ℕ := [3718472627, 2927097998882, 5793278831259, 915678783518, 1323587424492, 10062708663506, 79180119446861, 185995818488512, 193373343353873, 97645333194468, 20336258327231, 1594422062919, 1659150314730, 907422765847, 460715296362, 86914201457, 6034148374, 109343602, 14973862, 782821, 37]
private def numB2row23 : List ℕ := [10926670854, 4825168296185, 12037267768578, 6782155381687, 1377113760773, 10336710775317, 86781050515286, 207564005175449, 231031857650240, 133044765099611, 37405153370566, 2046178300073, 1696829673967, 961980975744, 432873197141, 87399784990, 7379061407, 52232528, 12601179, 623608]
private def numB2row24 : List ℕ := [26818378365, 6977561679692, 20869857638825, 18968421913422, 3413193211403, 8913710933560, 83862886817185, 207007255640932, 244008025631687, 155828754862434, 53531058135397, 7494563373094, 976731389530, 897272783345, 380077112982, 79008962049, 7531246672, 176592887, 11749178, 481501]
private def numB2row25 : List ℕ := [55339293686, 8858702994453, 30665992277560, 37310538871521, 16985381425856, 9560748743379, 70738792360848, 182881081700967, 227542040390856, 158122295043815, 62838766154750, 12769412470425, 338839941910, 662874427972, 303053906015, 64730604072, 6687886207, 233678250, 10832919, 357866, 2]
private def numB2row26 : List ℕ := [96386085897, 9880538776894, 38507157747743, 57606021616814, 39473547269815, 17441313529262, 53551064624251, 141713745063098, 186268955889349, 139284917394676, 61953039483881, 15700330240784, 1669354546583, 317301270631, 208100594742, 47319955911, 5225933186, 227584035, 9222766, 252957]
private def numB2row27 : List ℕ := [141846766732, 9685862717257, 41504546886638, 72635927476417, 64406200512030, 33719482347929, 40975976722594, 96430312755433, 132766547325598, 106122370393541, 51766104306248, 15281848353303, 2428807550558, 4937171881, 113877546555, 29850339018, 3549909629, 179163808, 6966413, 166702]
private def numB2row28 : List ℕ := [175827879371, 8347002110730, 38478351121235, 76145052530890, 81157614827035, 52099093081396, 37237707926443, 59825982476710, 82153127244101, 69467284105738, 36646223647735, 12138978401916, 2405134400765, 193280304300, 41815138606, 15451915435, 2035973330, 115144263, 4506262, 99353]
private def numB2row29 : List ℕ := [181752626788, 6320031672653, 30695038700630, 66926424548647, 81976962879074, 62436471842085, 38582393876488, 37285824768945, 44948957541600, 38955330448973, 21878596148960, 7930944060555, 1817254310688, 227713666273, 2247089011, 6027553880, 940770033, 58700234, 2377273, 50858]
private def numB2row30 : List ℕ := [153116282687, 4193696474712, 21045615832817, 49481799127746, 67501259895841, 58884208590408, 37623277988141, 25546213984598, 23087072592787, 18980530877138, 11009575313377, 4262664107158, 1080702425057, 167401553458, 9976187597, 1431350177, 325705272, 22267643, 945720, 20467]
private def numB2row31 : List ℕ := [99689309858, 2420825270101, 12364833922250, 30769529888723, 45627405514580, 44270413577543, 30674167262012, 18274975790675, 12099460954712, 8423076756591, 4747673976278, 1894553109031, 511682232892, 89168991669, 8295319002, 16519721, 74766763, 5589908, 247007, 5530]
private def numB2row32 : List ℕ := [42875246767, 1193880626158, 6185208001037, 16041939703784, 25347051711059, 26700276705582, 20066130385025, 11894948983010, 6535978172055, 3645086402194, 1837093183759, 714119541466, 196351854051, 36091367990, 3932943205, 164601256, 8859770, 732839, 30756, 697]
private def numB2row33 : List ℕ := [2568901840, 482494553801, 2597582827632, 6961593318387, 11533018466388, 12924615271151, 10393508357724, 6395164867815, 3299998884376, 1561647111271, 674369402698, 240222988419, 63724584778, 11650163141, 1312118692, 69053069, 282599, 32248, 118, 17]
private def numB2row34 : List ℕ := [14224900978, 144145166194, 887375592629, 2475552324024, 4258819681603, 4996257370826, 4230160754257, 2713617034260, 1395937872441, 611568032594, 233899273791, 74840140464, 18461139553, 3218731580, 350895537, 18088930, 52776, 7785, 48]
private def numB2row35 : List ℕ := [13987717691, 21197522173, 228809986002, 696197812739, 1249546535350, 1521318980245, 1337982208730, 887641958799, 462679773998, 197278333917, 70469257634, 20752376399, 4760872410, 784910395, 82195412, 4171991, 2428, 976]
private def numB2row36 : List ℕ := [7837459158, 6121816505, 35541081849, 142241960066, 277051152869, 352578623906, 320559983303, 218274978366, 115278578143, 48665078424, 16738755741, 4659272582, 1007332313, 157446356, 15784813, 782852, 2601, 81]
private def numB2row37 : List ℕ := [2924347091, 5161484264, 842962359, 16294699725, 40944979762, 57113699249, 54457750950, 38139150221, 20407589026, 8575692745, 2878406394, 769519651, 158630672, 23623693, 2263996, 108671, 552]
private def numB2row38 : List ℕ := [727362676, 1668743737, 2018086616, 525792203, 2525837135, 5089076004, 5502474947, 4074831846, 2228459231, 934427628, 306828679, 79094670, 15590533, 2207918, 199961, 8970, 33]
private def numB2row39 : List ℕ := [112829511, 293654500, 474122819, 483747596, 275649315, 4751620, 149077684, 154224045, 92885048, 39031253, 12182460, 2905117, 523970, 66991, 5310, 201]
private def numB2row40 : List ℕ := [9198482, 25009507, 44398198, 55120881, 50170652, 34904567, 19531778, 9431603, 4218844, 1764729, 640594, 183313, 38672, 5721, 538, 25]
private def numB2row41 : List ℕ := [215431, 415516, 491553, 337210, 88037, 61807, 84766, 57569, 28700, 9891, 1910, 141]
private def numB2row42 : List ℕ := [655, 17364, 49489, 75556, 71881, 43524, 15891, 2840, 3, 57]
private def numB2row43 : List ℕ := [1080, 2881, 5040, 6049, 5040, 2881, 1080, 241, 24]
def numB2 : Bi := body19 [numB2row0, numB2row1, numB2row2, numB2row3, numB2row4, numB2row5, numB2row6, numB2row7, numB2row8, numB2row9, numB2row10, numB2row11, numB2row12, numB2row13, numB2row14, numB2row15, numB2row16, numB2row17, numB2row18, numB2row19, numB2row20, numB2row21, numB2row22, numB2row23, numB2row24, numB2row25, numB2row26, numB2row27, numB2row28, numB2row29, numB2row30, numB2row31, numB2row32, numB2row33, numB2row34, numB2row35, numB2row36, numB2row37, numB2row38, numB2row39, numB2row40, numB2row41, numB2row42, numB2row43]
def numB : Bi := lead 18 numB0 numB1 numB2

private def denHrow4 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33]
private def denHrow5 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 18, 20, 22, 24, 26, 28, 30, 800]
private def denHrow6 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 775, 741, 683, 601, 495, 365, 211, 10273]
private def denHrow7 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 16200, 12500, 8712, 5112, 1976, 421, 1801, 90400]
private def denHrow8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 219331, 123501, 48577, 2568, 30186, 37660, 31500, 612001, 1190, 720, 380, 160, 42]
private def denHrow9 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 2155230, 723300, 98143, 436873, 457575, 326621, 176851, 3365600, 36891, 18541, 7791, 2441, 421]
private def denHrow10 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 16357735, 1529361, 4055832, 4456584, 2867280, 1247568, 347130, 15367969, 507654, 205416, 66728, 15600, 2142]
private def denHrow11 : List ℕ := [0, 0, 0, 9, 71, 337, 1177, 3361, 99667584, 15918621, 37434717, 24468049, 8695571, 550005, 1072140, 58658528, 4145961, 1311445, 325205, 60521, 7561]
private def denHrow12 : List ℕ := [0, 0, 0, 368, 2860, 12000, 35952, 85440, 500383333, 210633820, 211093124, 75633120, 2831895, 17157281, 7582201, 188482977, 22867244, 5510052, 1046900, 166360, 21042]
private def denHrow13 : List ℕ := [0, 0, 0, 8073, 54841, 197173, 492955, 942481, 2109139398, 1449287781, 807973519, 45114697, 151684676, 82725300, 10005210, 518458784, 92787055, 16562989, 2396851, 352321, 49645]
private def denHrow14 : List ℕ := [0, 0, 0, 112368, 654260, 1961076, 3928736, 5658640, 7569943093, 7231096820, 1958976624, 839925817, 720362215, 147743541, 53727060, 1251940833, 296390376, 37340532, 3931860, 605880, 103782]
private def denHrow15 : List ℕ := [0, 0, 0, 1114721, 5420751, 12994537, 19326693, 17573153, 23385761928, 28590094081, 1211660077, 5024706288, 1724823412, 201807509, 289187221, 2713597056, 786535771, 63027253, 3998665, 888241, 197905]
private def denHrow16 : List ℕ := [0, 0, 0, 8389184, 32882460, 58666284, 53099480, 4965168, 62679158911, 93244515980, 14581343965, 16536757393, 1139297719, 1894500048, 598669200, 5314764897, 1801513494, 69236208, 404549, 1217520, 351162]
private def denHrow17 : List ℕ := [0, 0, 0, 49788105, 149197531, 169094881, 13847121, 188515056, 146527785126, 256561634261, 86329220978, 34735483512, 7816547987, 5243611605, 235630531, 9292012512, 3633654053, 3532356, 12127890, 1881921, 584263, 572, 46]
private def denHrow18 : List ℕ := [0, 0, 0, 239141136, 501563520, 189437040, 540455581, 739459585, 299817066565, 603734221820, 304010928387, 35435643337, 35610518554, 6733560176, 2018065501, 14171475617, 6469590550, 256337245, 28898241, 3650480, 885150, 5193, 185]
private def denHrow19 : List ℕ := [0, 0, 0, 946743625, 1159440181, 853767756, 2375299220, 806473056, 538698339126, 1225400768581, 809822274624, 57381782257, 82985341817, 3459903216, 5892962400, 18466650816, 10068784651, 792551736, 35879220, 7224721, 1127449, 17468, 276]
private def denHrow20 : List ℕ := [0, 0, 0, 3130375312, 1192918640, 5550394861, 4629718241, 3190213136, 854193672379, 2157797970260, 1747772028333, 381361378512, 114126775126, 35529250009, 6893928241, 20569069121, 13533886762, 1604763397, 7523469, 11422040, 1118250, 31373, 185]
private def denHrow21 : List ℕ := [0, 0, 0, 8728756409, 3764381140, 16688928744, 191750273, 15166518225, 1204152968286, 3313334255121, 3149197551236, 1081695770761, 40420099435, 81900506604, 2271356851, 20667813472, 15684387239, 2475324504, 68083385, 12794721, 861715, 36212, 46]
private def denHrow22 : List ℕ := [2, 72, 1026, 20671725392, 25024263211, 29136337885, 28378788550, 26203605504, 1518580746883, 4461183184500, 4817982478981, 2184922150128, 243060693539, 102529268941, 22736575440, 21105189889, 15988210014, 3076216381, 165433608, 9243120, 592578, 32033]
private def denHrow23 : List ℕ := [67, 2013, 23485, 41789838809, 81710621090, 14876811708, 88637650865, 798604657, 1706865848028, 5294435013221, 6332878251040, 3487448699089, 763618869702, 42697162060, 41306050981, 23278230272, 14929641741, 3228626520, 239956853, 2720481, 460867, 25696]
private def denHrow24 : List ℕ := [1006, 25448, 236496, 72364418192, 192788464911, 83950573404, 142028736276, 99956551537, 1668833370793, 5546431515880, 7214655885713, 4589795228712, 1397566627029, 116450690720, 37683083520, 24684801441, 13187521010, 2993549941, 267501988, 3306281, 423570, 20065]
private def denHrow25 : List ℕ := [9405, 192229, 1362799, 107553307873, 358806838110, 328388307553, 77735428205, 242751984624, 1349583679548, 5093642105521, 7155491563968, 5094579324313, 1911056625946, 324628482193, 4328623801, 21153093472, 10869857971, 2515487940, 251692507, 6941400, 402067, 15136]
private def denHrow26 : List ℕ := [60374, 961308, 4832112, 137308911040, 545172236561, 719740144656, 228545663683, 274366709217, 839861961985, 4030222652620, 6163091091125, 4823337367968, 2099204246465, 489572201496, 43817162041, 11891416161, 7887030490, 1903395961, 206646356, 7943481, 358722, 10913]
private def denHrow27 : List ℕ := [282517, 3316753, 10101505, 150503897345, 687324523570, 1151219087065, 778916987800, 20412889808, 396176989410, 2688733494341, 4563910077760, 3900804716041, 1906424005512, 540586654861, 81201767220, 766142464, 4617536159, 1255187196, 147512049, 6904040, 286147, 7392]
private def denHrow28 : List ℕ := [998104, 7874628, 7941276, 141400301416, 724706911411, 1442947819284, 1374026916025, 512078899968, 264042042031, 1513925494400, 2869554596833, 2677854274416, 1443671103369, 470646821820, 91159499161, 7156346528, 1839217998, 684238645, 89104452, 4795681, 196434, 4577]
private def denHrow29 : List ℕ := [2721005, 11874433, 18854376, 113569855865, 640990584690, 1458233759353, 1719630530296, 1064685990833, 443684929410, 798184591601, 1533380335652, 1548124108585, 909641648032, 330418896921, 75246683640, 9496882849, 146048463, 282519216, 43412189, 2615920, 110419, 2464]
private def denHrow30 : List ℕ := [5801166, 6690672, 69301159, 77747462304, 475531071001, 1202986551180, 1650774096623, 1323256393216, 685921065121, 512531696900, 732683581059, 756846141504, 475416243147, 187927453028, 47931095131, 7538640064, 451392671, 71552557, 15808000, 1051841, 46914, 1057]
private def denHrow31 : List ℕ := [9743857, 17095608, 94045032, 45242397993, 295288968360, 813720736477, 1251458452608, 1184687076145, 743959534194, 420379864081, 357739120596, 325926924697, 208292601114, 86964718597, 23938559640, 4262421409, 406201944, 256717, 3771881, 274560, 13105, 308]
private def denHrow32 : List ℕ := [12926320, 56528117, 27933037, 22279191720, 152996143481, 451352228292, 757825784661, 806870094032, 583640969545, 329627237040, 196695892933, 135483250560, 79934389549, 33479708892, 9538517941, 1806025312, 203009921, 8714808, 436240, 34441, 1764, 45]
private def denHrow33 : List ℕ := [13519085, 90803272, 118986637, 9101436761, 65773896700, 204776147953, 367756260116, 426620823249, 341908764426, 205855775401, 108738274128, 58001131033, 28904885022, 11313395689, 3163309080, 601553441, 70316488, 3832993]
private def denHrow34 : List ℕ := [11076646, 97464049, 241934814, 2830051880, 23058587551, 75466036368, 142770362855, 176318637072, 152037323785, 97482579700, 50844444289, 23795458128, 10100718759, 3540480552, 928715671, 169593984, 19245973, 1023948]
private def denHrow35 : List ℕ := [7029155, 74738412, 251903257, 428371649, 6200870990, 22085929225, 43884864632, 56838325265, 51600826620, 34693340341, 18379572068, 8192704153, 3153359742, 1003202537, 244476000, 42263969, 4596562, 236197]
private def denHrow36 : List ℕ := [3393786, 41496049, 169244664, 175996985, 1012358901, 4770724284, 10299104201, 14009176816, 13244017393, 9211916600, 4960011321, 2170798176, 791682269, 235284196, 53809561, 8807392, 914363, 45144]
private def denHrow37 : List ℕ := [1213833, 16493604, 76670551, 160464168, 47263591, 585384985, 1650462856, 2467224625, 2453899752, 1761868361, 962728932, 418047265, 147705844, 41914909, 9121230, 1422849, 141270, 6697]
private def denHrow38 : List ℕ := [308982, 4546961, 23184240, 60548153, 82730680, 26134933, 117023257, 253554896, 285563809, 216654360, 120989001, 52449936, 18168437, 4996152, 1047481, 157088, 14995, 684]
private def denHrow39 : List ℕ := [52613, 820600, 4460281, 12950608, 22777271, 24389724, 12944597, 3479745, 12833622, 12275241, 7365248, 3230305, 1105104, 297529, 60720, 8833, 816, 37]
private def denHrow40 : List ℕ := [5448, 87649, 494208, 1509817, 2900700, 3731113, 3282944, 1960465, 762588, 174801, 17952]
private def denHrow41 : List ℕ := [329, 4840, 26533, 79728, 151141, 192060, 167091, 98736, 38035, 8640, 881]
private def denHrow42 : List ℕ := [22, 221, 990, 2641, 4620, 5545, 4620, 2641, 990, 221, 22]
def denH : Bi := body19 [[], [], [], [], denHrow4, denHrow5, denHrow6, denHrow7, denHrow8, denHrow9, denHrow10, denHrow11, denHrow12, denHrow13, denHrow14, denHrow15, denHrow16, denHrow17, denHrow18, denHrow19, denHrow20, denHrow21, denHrow22, denHrow23, denHrow24, denHrow25, denHrow26, denHrow27, denHrow28, denHrow29, denHrow30, denHrow31, denHrow32, denHrow33, denHrow34, denHrow35, denHrow36, denHrow37, denHrow38, denHrow39, denHrow40, denHrow41, denHrow42]
def eqn := quart numA numB denH (Bi.num 86) (neg (Bi.num 18)) (Bi.num 4) (Bi.num 1850) (neg (Bi.num 777)) (Bi.num 259)

def anchor : ℕ := stripe (stripe (2^158) 250 66) 22750 139
def drift : ℕ :=
  let p := split (2^250 : ℕ) (2^22750) eqn
  let q := split (2^250 : ℕ) (2^22750) rel37
  anchor + (p.1 - p.2) / (q.1 - q.2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem equation (s t : ℚ) (h : value s t rel37 = 0) : value s t eqn = 0 := by
  refine certifyDiv eqn rel37 250 22750 (2^159-1) 66 139 drift anchor
    ?_ ?_ ?_ ?_ s t h
  all_goals decide +kernel
end
end Plane37

namespace Plane29
open Plane17 Plane17.Bi PlaneRec Level23
noncomputable section

set_option maxHeartbeats 2000000 in
private theorem branch (s t : ℚ) (d : ℤ) (hd0 : 0 < d)
    (hs : E s (12*d)) (ht : E t d) (hf : value s t rel29 = 0) :
    ∃ x y : ℚ, E x d ∧ y^2 = 1-4*x-12*x^2+2*x^3+8*x^4+8*x^5-7*x^6 := by
  have ha := eval_lead hd0 hs ht 10 numA0 numA1 numA2 (by omega) (by norm_num; omega)
  have hb := eval_lead hd0 hs ht 9 numB0 numB1 numB2 (by omega) (by norm_num; omega)
  change E (value s t numA) _ at ha
  change E (value s t numB) _ at hb
  have h := equation s t hf
  unfold eqn at h
  rw [eval_quart] at h
  simp only [Bi.value,Nat.cast_ofNat] at h
  obtain ⟨y,hy⟩ := dehom (-15) (-8) (-2) 58 58 29 ha.ne hb.ne h
  let x := value s t numA/value s t numB
  refine ⟨x,y,(ha.div hb).atEq (by norm_num; omega), ?_⟩
  rw [hy]
  unfold x
  ring

theorem model (z : ℕ → ℚ) (C : ℚ) (h1 : z 1 = 0) (h2 : z 2 = 1) (h15 : z 15 = z 14)
    (hd : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 14 → z i ≠ z j)
    (hr : ∀ i : ℕ, 3 ≤ i → i ≤ 14 → z (i-1) * z i^2 * z (i+1) = C*(1-z i))
    (d : ℤ) (hd0 : 0 < d) (hs : E (z 3) (12*d)) (ht : E (z 4) d) :
    ∃ x y : ℚ, E x d ∧ y^2 = 1-4*x-12*x^2+2*x^3+8*x^4+8*x^5-7*x^6 := by
  have hf := relation29 z C h1 h2 h15 hd hr
  exact branch _ _ d hd0 hs ht hf
end
end Plane29

namespace Plane31
open Plane17 Plane17.Bi PlaneRec Level23
noncomputable section

set_option maxHeartbeats 2000000 in
private theorem branch (s t : ℚ) (d : ℤ) (hd0 : 0 < d)
    (hs : E s (13*d)) (ht : E t d) (hf : value s t rel31 = 0) :
    ∃ x y : ℚ, E x d ∧ y^2 = (1-6*x-5*x^2-x^3)*(1-2*x-x^2+3*x^3) := by
  have ha := eval_lead hd0 hs ht 12 numA0 numA1 numA2 (by omega) (by norm_num; omega)
  have hb := eval_lead hd0 hs ht 11 numB0 numB1 numB2 (by omega) (by norm_num; omega)
  change E (value s t numA) _ at ha
  change E (value s t numB) _ at hb
  have h := equation s t hf
  unfold eqn at h
  rw [eval_quart] at h
  simp only [Bi.value,Nat.cast_ofNat] at h
  obtain ⟨y,hy⟩ := dehom (-11) (-5) (-4) 31 31 31 ha.ne hb.ne h
  let x := value s t numA/value s t numB
  refine ⟨x,y,(ha.div hb).atEq (by norm_num; omega), ?_⟩
  rw [hy]
  unfold x
  ring

theorem model (z : ℕ → ℚ) (C : ℚ) (h1 : z 1 = 0) (h2 : z 2 = 1) (h16 : z 16 = z 15)
    (hd : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 15 → z i ≠ z j)
    (hr : ∀ i : ℕ, 3 ≤ i → i ≤ 15 → z (i-1) * z i^2 * z (i+1) = C*(1-z i))
    (d : ℤ) (hd0 : 0 < d) (hs : E (z 3) (13*d)) (ht : E (z 4) d) :
    ∃ x y : ℚ, E x d ∧ y^2 = (1-6*x-5*x^2-x^3)*(1-2*x-x^2+3*x^3) := by
  have hf := relation31 z C h1 h2 h16 hd hr
  exact branch _ _ d hd0 hs ht hf
end
end Plane31

namespace Plane37
open Plane17 Plane17.Bi PlaneRec Level23
noncomputable section

set_option maxHeartbeats 3000000 in
private theorem to_elliptic {x y : ℚ} {d : ℤ} (hd : 0 < d) (hx : E x d)
    (hy : y^2 = 1+8*x-20*x^2+28*x^3-24*x^4+12*x^5-4*x^6) :
    ∃ a b : ℚ, a ≠ 0 ∧ b^2 + 10*a*b + 37*b = a^3 := by
  let t := 1-2*x
  have ht : t ≠ 0 := (e1.sub (e2.mul hx).v (by omega)).ne
  have ht1 : t^2 ≠ 1 := by
    intro h
    have h1 : x - 1 ≠ 0 := by
      rw [← neg_sub 1 x]
      exact neg_ne_zero.mpr (e1.sub hx.v hd).ne
    have h2 : 4*x*(x-1) = 0 := by
      unfold t at h
      linear_combination h
    exact mul_ne_zero (mul_ne_zero (by norm_num) hx.ne) h1 h2
  let z := 1 / t^2
  let v := 4*y/t^3
  have hz : z-1 ≠ 0 := sub_ne_zero.mpr (by
    unfold z
    rw [ne_eq,div_eq_iff (pow_ne_zero 2 ht),one_mul]
    exact Ne.symm ht1)
  have hv : v^2 = 37*z^3-11*z^2-9*z-1 := by
    unfold v z
    field_simp
    unfold t
    linear_combination 16*hy
  refine ⟨37*(z-1)/4, 37*(v-10*z+6)/8, div_ne_zero (mul_ne_zero (by norm_num) hz) (by norm_num), ?_⟩
  linear_combination (1369/64)*hv

set_option maxHeartbeats 2000000 in
private theorem branch (s t : ℚ) (d : ℤ) (hd0 : 0 < d)
    (hs : E s (16*d)) (ht : E t d) (hf : value s t rel37 = 0) :
    ∃ x y : ℚ, E x d ∧ y^2 = 1+8*x-20*x^2+28*x^3-24*x^4+12*x^5-4*x^6 := by
  have ha := eval_lead hd0 hs ht 19 numA0 numA1 numA2 (by omega) (by norm_num; omega)
  have hb := eval_lead hd0 hs ht 18 numB0 numB1 numB2 (by omega) (by norm_num; omega)
  change E (value s t numA) _ at ha
  change E (value s t numB) _ at hb
  have h := equation s t hf
  unfold eqn at h
  rw [eval_quart] at h
  simp only [Bi.value,Nat.cast_ofNat] at h
  obtain ⟨y,hy⟩ := dehom 86 (-18) 4 1850 (-777) 259 ha.ne hb.ne h
  let x := value s t numA/value s t numB
  refine ⟨x,y,(ha.div hb).atEq (by norm_num; omega), ?_⟩
  rw [hy]
  unfold x
  ring

theorem model (z : ℕ → ℚ) (C : ℚ) (h1 : z 1 = 0) (h2 : z 2 = 1) (h19 : z 19 = z 18)
    (hd : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 18 → z i ≠ z j)
    (hr : ∀ i : ℕ, 3 ≤ i → i ≤ 18 → z (i-1) * z i^2 * z (i+1) = C*(1-z i))
    (d : ℤ) (hd0 : 0 < d) (hs : E (z 3) (16*d)) (ht : E (z 4) d) :
    ∃ x y : ℚ, x ≠ 0 ∧ y^2 + 10*x*y + 37*y = x^3 := by
  have hf := relation37 z C h1 h2 h19 hd hr
  obtain ⟨x,y,hx,hy⟩ := branch _ _ d hd0 hs ht hf
  exact to_elliptic hd0 hx hy
end
end Plane37

namespace Plane29
theorem reduction (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = 29) : ∃ x y : ℚ, x ≠ 0 ∧ Level23.V x 1 ∧ y^2=Level29.F.eval x := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩
  have hb : PlaneOrbit.Boundary 29 14 := by unfold PlaneOrbit.Boundary; decide +kernel
  obtain ⟨z,C,d,h1,h2,h3,h4,h5,h6,h7,h8⟩ := PlaneOrbit.necessary hb E P ho
  norm_num at h7
  obtain ⟨x,y,hx,hy⟩ := model z C h1 h2 h3 h4 h5 d h6 h7 h8
  refine ⟨x,y,hx.1,.inr (by rw [hx.2];omega),?_⟩
  simpa only [Level29.F,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_pow] using hy
end Plane29

namespace Plane31
theorem reduction (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = 31) : ∃ x y : ℚ, x ≠ 0 ∧ Level23.V x 1 ∧ y^2=Level31.F.eval x := by
  let _ : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩
  have hb : PlaneOrbit.Boundary 31 15 := by unfold PlaneOrbit.Boundary; decide +kernel
  obtain ⟨z,C,d,h1,h2,h3,h4,h5,h6,h7,h8⟩ := PlaneOrbit.necessary hb E P ho
  norm_num at h7
  obtain ⟨x,y,hx,hy⟩ := model z C h1 h2 h3 h4 h5 d h6 h7 h8
  refine ⟨x,y,hx.1,.inr (by rw [hx.2];omega),?_⟩
  simpa only [Level31.F,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_pow] using hy
end Plane31

namespace Plane37
theorem reduction (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = 37) : ∃ x y : ℚ, x ≠ 0 ∧ y^2+10*x*y+37*y=x^3 := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide +kernel⟩
  have hb : PlaneOrbit.Boundary 37 18 := by unfold PlaneOrbit.Boundary; decide +kernel
  obtain ⟨z,C,d,h1,h2,h3,h4,h5,h6,h7,h8⟩ := PlaneOrbit.necessary hb E P ho
  norm_num at h7
  exact model z C h1 h2 h3 h4 h5 d h6 h7 h8
end Plane37
