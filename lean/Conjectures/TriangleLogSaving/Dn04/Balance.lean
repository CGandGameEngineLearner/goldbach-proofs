import Conjectures.TriangleLogSaving.Dn04.Forced
import Conjectures.TriangleLogSaving.Dn04.Ledger
import Conjectures.TriangleLogSaving.Dn04.Low
import Conjectures.TriangleLogSaving.Dn04.Check00
import Conjectures.TriangleLogSaving.Dn04.Check01
import Conjectures.TriangleLogSaving.Dn04.Check02
import Conjectures.TriangleLogSaving.Dn04.Check04
import Conjectures.TriangleLogSaving.Dn04.Check05
import Conjectures.TriangleLogSaving.Dn04.Check06
import Conjectures.TriangleLogSaving.Dn04.Check07
import Conjectures.TriangleLogSaving.Dn04.Check08
import Conjectures.TriangleLogSaving.Dn04.Check09
import Conjectures.TriangleLogSaving.Dn04.Check11
import Conjectures.TriangleLogSaving.Dn04.Check12
import Conjectures.TriangleLogSaving.Dn04.Check13
import Conjectures.TriangleLogSaving.Dn04.Check14
import Conjectures.TriangleLogSaving.Dn04.Check15
import Conjectures.TriangleLogSaving.Dn04.Check18
import Conjectures.TriangleLogSaving.Dn04.Check19
import Conjectures.TriangleLogSaving.Dn04.Check20
import Conjectures.TriangleLogSaving.Dn04.Check22
import Conjectures.TriangleLogSaving.Dn04.Check23
import Conjectures.TriangleLogSaving.Dn04.Check24
import Conjectures.TriangleLogSaving.Dn04.Check25
import Conjectures.TriangleLogSaving.Dn04.Check26
import Conjectures.TriangleLogSaving.Dn04.Check28
import Conjectures.TriangleLogSaving.Dn04.Check29
import Conjectures.TriangleLogSaving.Dn04.Check30
import Conjectures.TriangleLogSaving.Dn04.Check31
import Conjectures.TriangleLogSaving.Dn04.Check32
import Conjectures.TriangleLogSaving.Dn04.Check33
import Conjectures.TriangleLogSaving.Dn04.Check34
import Conjectures.TriangleLogSaving.Dn04.Check35
import Conjectures.TriangleLogSaving.Dn04.Check36
import Conjectures.TriangleLogSaving.Dn04.Check37
import Conjectures.TriangleLogSaving.Dn04.Check38
import Conjectures.TriangleLogSaving.Dn04.Check39
import Conjectures.TriangleLogSaving.Dn04.Check40
import Conjectures.TriangleLogSaving.Dn04.Check41
import Conjectures.TriangleLogSaving.Dn04.Check42
import Conjectures.TriangleLogSaving.Dn04.Check43
import Conjectures.TriangleLogSaving.Dn04.Check44
import Conjectures.TriangleLogSaving.Dn04.Check45
import Conjectures.TriangleLogSaving.Dn04.Check46
import Conjectures.TriangleLogSaving.Dn04.Check47

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

lemma prune {p : ℕ} {xs ys : List ℕ} (ht : tracked p xs)
    (hr : ∀ j ∈ xs, j ∈ ys ∨ forces j) : tracked p ys := by
  intro S T H j hj i hi hd
  exact (hr _ (ht S T H j hj i hi hd)).resolve_right (fun h => h S T H.hs H.ht H.hd hj)
set_option maxRecDepth 6400 in
lemma pin8163833 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 600799593 + (sign S T 2805034503 + 0)) = 0 := by
  have ht : tracked 8163833 [600799593,2805034503] := by
    intro S T H j hj
    exact hit8163833 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 8163833 [600799593,2805034503] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin7477741 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2781109739 + (sign S T 3332305478 + 0)) = 0 := by
  have ht : tracked 7477741 [2781109739,3332305478] := by
    intro S T H j hj
    exact hit7477741 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 7477741 [2781109739,3332305478] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin6644147 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 746554323 + (sign S T 1432294238 + 0)) = 0 := by
  have ht : tracked 6644147 [746554323,1432294238] := by
    intro S T H j hj
    exact hit6644147 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 6644147 [746554323,1432294238] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin6083087 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2177456019 + (sign S T 3164091663 + 0)) = 0 := by
  have ht : tracked 6083087 [2177456019,3164091663] := by
    intro S T H j hj
    exact hit6083087 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 6083087 [2177456019,3164091663] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin6019193 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1148254889 + (sign S T 3118202654 + 0)) = 0 := by
  have ht : tracked 6019193 [1148254889,3118202654] := by
    intro S T H j hj
    exact hit6019193 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 6019193 [1148254889,3118202654] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin5748557 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1697866664 + (sign S T 2390852363 + 0)) = 0 := by
  have ht : tracked 5748557 [1697866664,2390852363] := by
    intro S T H j hj
    exact hit5748557 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 5748557 [1697866664,2390852363] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin5745599 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1707097634 + (sign S T 2188933758 + 0)) = 0 := by
  have ht : tracked 5745599 [1707097634,2188933758] := by
    intro S T H j hj
    exact hit5745599 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 5745599 [1707097634,2188933758] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin5726293 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2146721189 + (sign S T 3281055239 + 0)) = 0 := by
  have ht : tracked 5726293 [2146721189,3281055239] := by
    intro S T H j hj
    exact hit5726293 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 5726293 [2146721189,3281055239] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin4814363 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 128714429 + (sign S T 2297620964 + 0)) = 0 := by
  have ht : tracked 4814363 [128714429,2297620964] := by
    intro S T H j hj
    exact hit4814363 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 4814363 [128714429,2297620964] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin4766383 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 310029039 + (sign S T 957906654 + 0)) = 0 := by
  have ht : tracked 4766383 [310029039,957906654] := by
    intro S T H j hj
    exact hit4766383 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 4766383 [310029039,957906654] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin4663501 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 85596884 + (sign S T 1751981088 + 0)) = 0 := by
  have ht : tracked 4663501 [85596884,1751981088] := by
    intro S T H j hj
    exact hit4663501 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 4663501 [85596884,1751981088] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin4807079 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 180123489 + (sign S T 401249123 + 0)) = 0 := by
  have ht : tracked 4807079 [180123489,401249123,2144566674] := by
    intro S T H j hj
    exact hit4807079 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 4807079 [180123489,401249123] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2144566674) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin2103977 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 830911058 + (sign S T 3281055239 + 0)) = 0 := by
  have ht : tracked 2103977 [830911058,3281055239] := by
    intro S T H j hj
    exact hit2103977 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 2103977 [830911058,3281055239] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin1496641 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1058273823 + (sign S T 1707097634 + 0)) = 0 := by
  have ht : tracked 1496641 [1058273823,1707097634] := by
    intro S T H j hj
    exact hit1496641 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 1496641 [1058273823,1707097634] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin1055269 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 785827604 + (sign S T 1394013798 + 0)) = 0 := by
  have ht : tracked 1055269 [785827604,1394013798] := by
    intro S T H j hj
    exact hit1055269 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 1055269 [785827604,1394013798] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin1463933 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2574240968 + (sign S T 2730577794 + 0)) = 0 := by
  have ht : tracked 1463933 [2574240968,2730577794,2840676774] := by
    intro S T H j hj
    exact hit1463933 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 1463933 [2574240968,2730577794] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2840676774) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin4391 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 180123489 + (sign S T 1726782983 + (sign S T 2875103054 + (sign S T 3017106918 + (sign S T 3026398274 + (sign S T 3131935959 + 0)))))) = 0 := by
  have ht : tracked 4391 [180123489,218694033,491228078,1726782983,2247866268,2875103054,3017106918,3026398274,3105300153,3131935959,3153671409,3156718763,3197076444,3332341199] := small_degree (by decide) (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hr : tracked 4391 [180123489,1726782983,2875103054,3017106918,3026398274,3131935959] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force218694033) (list_cover (Or.inr force491228078) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2247866268) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3105300153) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3153671409) (list_cover (Or.inr force3156718763) (list_cover (Or.inr force3197076444) (list_cover (Or.inr force3332341199) list_nil))))))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin695809 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 667541159 + (sign S T 2139177194 + 0)) = 0 := by
  have ht : tracked 695809 [667541159,2139177194] := by
    intro S T H j hj
    exact hit695809 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 695809 [667541159,2139177194] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin687061 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1432294238 + (sign S T 2995358013 + 0)) = 0 := by
  have ht : tracked 687061 [1432294238,2995358013] := by
    intro S T H j hj
    exact hit687061 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 687061 [1432294238,2995358013] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin676727 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2839040789 + (sign S T 3094166868 + 0)) = 0 := by
  have ht : tracked 676727 [2839040789,3094166868] := by
    intro S T H j hj
    exact hit676727 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 676727 [2839040789,3094166868] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin657607 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 893291079 + (sign S T 2268700749 + 0)) = 0 := by
  have ht : tracked 657607 [893291079,2268700749] := by
    intro S T H j hj
    exact hit657607 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 657607 [893291079,2268700749] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin698849 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1642786044 + (sign S T 3068664744 + 0)) = 0 := by
  have ht : tracked 698849 [1642786044,2367020348,3068664744] := by
    intro S T H j hj
    exact hit698849 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 698849 [1642786044,3068664744] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2367020348) (list_cover (Or.inl (by decide)) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin644519 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 867559683 + (sign S T 1993661154 + 0)) = 0 := by
  have ht : tracked 644519 [867559683,1993661154] := by
    intro S T H j hj
    exact hit644519 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 644519 [867559683,1993661154] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin597409 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 473024508 + (sign S T 3349562388 + 0)) = 0 := by
  have ht : tracked 597409 [473024508,1802259533,3349562388] := by
    intro S T H j hj
    exact hit597409 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 597409 [473024508,3349562388] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1802259533) (list_cover (Or.inl (by decide)) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin468619 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 12628329 + (sign S T 118067604 + 0)) = 0 := by
  have ht : tracked 468619 [12628329,118067604] := by
    intro S T H j hj
    exact hit468619 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 468619 [12628329,118067604] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin405373 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1564681998 + (sign S T 2374211879 + (sign S T 3222189278 + 0))) = 0 := by
  have ht : tracked 405373 [1564681998,2374211879,3222189278] := by
    intro S T H j hj
    exact hit405373 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 405373 [1564681998,2374211879,3222189278] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin387683 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1513584534 + (sign S T 3196831118 + 0)) = 0 := by
  have ht : tracked 387683 [1513584534,3196831118] := by
    intro S T H j hj
    exact hit387683 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 387683 [1513584534,3196831118] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin381523 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 513512634 + (sign S T 2146721189 + 0)) = 0 := by
  have ht : tracked 381523 [513512634,2146721189] := by
    intro S T H j hj
    exact hit381523 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 381523 [513512634,2146721189] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin364643 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2586004659 + (sign S T 2785897058 + 0)) = 0 := by
  have ht : tracked 364643 [2586004659,2785897058] := by
    intro S T H j hj
    exact hit364643 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 364643 [2586004659,2785897058] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin1580707 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 853663494 + (sign S T 1044418559 + 0)) = 0 := by
  have ht : tracked 1580707 [853663494,1044418559,3146758869] := by
    intro S T H j hj
    exact hit1580707 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 1580707 [853663494,1044418559] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3146758869) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin561161 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 3055314908 + (sign S T 3359755278 + 0)) = 0 := by
  have ht : tracked 561161 [1671221829,3055314908,3359755278] := by
    intro S T H j hj
    exact hit561161 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 561161 [3055314908,3359755278] :=
    prune ht (list_cover (Or.inr force1671221829) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin291377 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 436413933 + (sign S T 1751981088 + 0)) = 0 := by
  have ht : tracked 291377 [436413933,1751981088] := by
    intro S T H j hj
    exact hit291377 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 291377 [436413933,1751981088] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin399557 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1370560224 + (sign S T 3220408653 + 0)) = 0 := by
  have ht : tracked 399557 [1370560224,2095106603,3220408653] := by
    intro S T H j hj
    exact hit399557 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 399557 [1370560224,3220408653] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2095106603) (list_cover (Or.inl (by decide)) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin352043 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2118302363 + (sign S T 2502733319 + 0)) = 0 := by
  have ht : tracked 352043 [2118302363,2123532023,2502733319,2948016729] := by
    intro S T H j hj
    exact hit352043 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 352043 [2118302363,2502733319] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2123532023) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2948016729) list_nil))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin264791 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1318408823 + (sign S T 2785897058 + 0)) = 0 := by
  have ht : tracked 264791 [205508763,1318408823,1875512574,2785897058] := by
    intro S T H j hj
    exact hit264791 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 264791 [1318408823,2785897058] :=
    prune ht (list_cover (Or.inr force205508763) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1875512574) (list_cover (Or.inl (by decide)) list_nil))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin186859 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2724161118 + (sign S T 2827867863 + 0)) = 0 := by
  have ht : tracked 186859 [2724161118,2827867863] := by
    intro S T H j hj
    exact hit186859 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 186859 [2724161118,2827867863] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin185681 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 649969674 + (sign S T 2730577794 + 0)) = 0 := by
  have ht : tracked 185681 [649969674,2730577794] := by
    intro S T H j hj
    exact hit185681 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 185681 [649969674,2730577794] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin347233 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 102722004 + (sign S T 3251560233 + 0)) = 0 := by
  have ht : tracked 347233 [102722004,930437013,1486574894,2938008834,3251560233] := by
    intro S T H j hj
    exact hit347233 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 347233 [102722004,3251560233] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force930437013) (list_cover (Or.inr force1486574894) (list_cover (Or.inr force2938008834) (list_cover (Or.inl (by decide)) list_nil)))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin4397 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 600799593 + (sign S T 746554323 + (sign S T 3104715213 + (sign S T 3191292143 + 0)))) = 0 := by
  have ht : tracked 4397 [147338534,600799593,746554323,822908228,950531153,1415197319,1819378353,1841247608,2307562649,2677826648,3104715213,3191292143,3364446003] := small_degree (by decide) (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hr : tracked 4397 [600799593,746554323,3104715213,3191292143] :=
    prune ht (list_cover (Or.inr force147338534) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force822908228) (list_cover (Or.inr force950531153) (list_cover (Or.inr force1415197319) (list_cover (Or.inr force1819378353) (list_cover (Or.inr force1841247608) (list_cover (Or.inr force2307562649) (list_cover (Or.inr force2677826648) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3364446003) list_nil)))))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin114649 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 241317104 + (sign S T 1318408823 + 0)) = 0 := by
  have ht : tracked 114649 [241317104,1318408823,2285781449] := by
    intro S T H j hj
    exact hit114649 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 114649 [241317104,1318408823] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2285781449) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin221401 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 49025669 + (sign S T 248669423 + (sign S T 300315804 + 0))) = 0 := by
  have ht : tracked 221401 [49025669,248669423,300315804,2472540963] := by
    intro S T H j hj
    exact hit221401 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 221401 [49025669,248669423,300315804] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2472540963) list_nil))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin112771 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2502733319 + (sign S T 3327801659 + 0)) = 0 := by
  have ht : tracked 112771 [2180095488,2398307373,2502733319,3327801659] := by
    intro S T H j hj
    exact hit112771 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 112771 [2502733319,3327801659] :=
    prune ht (list_cover (Or.inr force2180095488) (list_cover (Or.inr force2398307373) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin4441 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 225802689 + (sign S T 1137317939 + (sign S T 2390852363 + (sign S T 3197595809 + (sign S T 3349562388 + 0))))) = 0 := by
  have ht : tracked 4441 [81208304,225802689,402665648,454691829,965624438,1137317939,1142931363,1469078403,2390852363,2543978043,3190601234,3197595809,3207121754,3325803038,3349562388,3371545338,3383758088] := small_degree (by decide) (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hr : tracked 4441 [225802689,1137317939,2390852363,3197595809,3349562388] :=
    prune ht (list_cover (Or.inr force81208304) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force402665648) (list_cover (Or.inr force454691829) (list_cover (Or.inr force965624438) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1142931363) (list_cover (Or.inr force1469078403) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2543978043) (list_cover (Or.inr force3190601234) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3207121754) (list_cover (Or.inr force3325803038) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3371545338) (list_cover (Or.inr force3383758088) list_nil)))))))))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin4463 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1447862973 + (sign S T 1564681998 + (sign S T 3251560233 + (sign S T 3260450529 + 0)))) = 0 := by
  have ht : tracked 4463 [163118309,382834968,465021113,554411834,1183191809,1408499313,1447862973,1564681998,1917647279,2297748894,2483802438,3251560233,3260450529,3311440304,3352647183,3364060949] := small_degree (by decide) (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hr : tracked 4463 [1447862973,1564681998,3251560233,3260450529] :=
    prune ht (list_cover (Or.inr force163118309) (list_cover (Or.inr force382834968) (list_cover (Or.inr force465021113) (list_cover (Or.inr force554411834) (list_cover (Or.inr force1183191809) (list_cover (Or.inr force1408499313) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1917647279) (list_cover (Or.inr force2297748894) (list_cover (Or.inr force2483802438) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3311440304) (list_cover (Or.inr force3352647183) (list_cover (Or.inr force3364060949) list_nil))))))))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin127921 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 300315804 + (sign S T 2880354453 + 0)) = 0 := by
  have ht : tracked 127921 [300315804,2064176769,2880354453] := by
    intro S T H j hj
    exact hit127921 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 127921 [300315804,2880354453] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2064176769) (list_cover (Or.inl (by decide)) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin125651 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 49025669 + (sign S T 2873534498 + 0)) = 0 := by
  have ht : tracked 125651 [49025669,1800003203,2309487159,2873534498,2988505163] := by
    intro S T H j hj
    exact hit125651 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 125651 [49025669,2873534498] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1800003203) (list_cover (Or.inr force2309487159) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2988505163) list_nil)))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin216263 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 103366974 + (sign S T 2730577794 + 0)) = 0 := by
  have ht : tracked 216263 [103366974,583470834,925863059,1536373508,2730577794] := by
    intro S T H j hj
    exact hit216263 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 216263 [103366974,2730577794] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force583470834) (list_cover (Or.inr force925863059) (list_cover (Or.inr force1536373508) (list_cover (Or.inl (by decide)) list_nil)))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin4483 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 310029039 + (sign S T 401249123 + (sign S T 3118202654 + 0))) = 0 := by
  have ht : tracked 4483 [232060703,310029039,401249123,468816899,1503663653,2370159164,2928047243,3118202654,3137347259] := small_degree (by decide) (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hr : tracked 4483 [310029039,401249123,3118202654] :=
    prune ht (list_cover (Or.inr force232060703) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force468816899) (list_cover (Or.inr force1503663653) (list_cover (Or.inr force2370159164) (list_cover (Or.inr force2928047243) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3137347259) list_nil)))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin110587 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2118302363 + (sign S T 2724161118 + 0)) = 0 := by
  have ht : tracked 110587 [652645434,1693648283,2118302363,2724161118,2943834318] := by
    intro S T H j hj
    exact hit110587 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 110587 [2118302363,2724161118] :=
    prune ht (list_cover (Or.inr force652645434) (list_cover (Or.inr force1693648283) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2943834318) list_nil)))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin74201 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 436413933 + (sign S T 2553368463 + 0)) = 0 := by
  have ht : tracked 74201 [436413933,946609589,2468477309,2553368463] := by
    intro S T H j hj
    exact hit74201 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 74201 [436413933,2553368463] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force946609589) (list_cover (Or.inr force2468477309) (list_cover (Or.inl (by decide)) list_nil))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin160877 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1478070573 + (sign S T 2137344519 + 0)) = 0 := by
  have ht : tracked 160877 [601773554,1478070573,2137344519,2725349954] := by
    intro S T H j hj
    exact hit160877 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 160877 [1478070573,2137344519] :=
    prune ht (list_cover (Or.inr force601773554) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2725349954) list_nil))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin102953 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1282159869 + (sign S T 3220408653 + 0)) = 0 := by
  have ht : tracked 102953 [305959523,1282159869,1680821688,2647110743,2662918158,2792405229,3220408653] := by
    intro S T H j hj
    exact hit102953 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 102953 [1282159869,3220408653] :=
    prune ht (list_cover (Or.inr force305959523) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1680821688) (list_cover (Or.inr force2647110743) (list_cover (Or.inr force2662918158) (list_cover (Or.inr force2792405229) (list_cover (Or.inl (by decide)) list_nil)))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin97301 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1513584534 + (sign S T 2374211879 + 0)) = 0 := by
  have ht : tracked 97301 [1513584534,1927016483,2209000913,2374211879,2828321778] := by
    intro S T H j hj
    exact hit97301 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 97301 [1513584534,2374211879] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1927016483) (list_cover (Or.inr force2209000913) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2828321778) list_nil)))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin147341 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1478070573 + (sign S T 2737287123 + (sign S T 3104715213 + 0))) = 0 := by
  have ht : tracked 147341 [112554549,1425175154,1478070573,2495058519,2737287123,3104715213] := by
    intro S T H j hj
    exact hit147341 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 147341 [1478070573,2737287123,3104715213] :=
    prune ht (list_cover (Or.inr force112554549) (list_cover (Or.inr force1425175154) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2495058519) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin109331 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1958335388 + (sign S T 2586004659 + 0)) = 0 := by
  have ht : tracked 109331 [1958335388,2126814459,2144307419,2586004659,2858457809,2890163799] := by
    intro S T H j hj
    exact hit109331 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 109331 [1958335388,2586004659] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2126814459) (list_cover (Or.inr force2144307419) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2858457809) (list_cover (Or.inr force2890163799) list_nil))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin59659 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 118067604 + (sign S T 473024508 + (sign S T 2268700749 + (sign S T 2839040789 + 0)))) = 0 := by
  have ht : tracked 59659 [118067604,473024508,1137029178,2087709489,2268700749,2776904403,2839040789,3062463744,3286483289] := by
    intro S T H j hj
    exact hit59659 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 59659 [118067604,473024508,2268700749,2839040789] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1137029178) (list_cover (Or.inr force2087709489) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2776904403) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3062463744) (list_cover (Or.inr force3286483289) list_nil)))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin506699 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 636308883 + (sign S T 3304079118 + 0)) = 0 := by
  have ht : tracked 506699 [636308883,2164831184,3304079118] := by
    intro S T H j hj
    exact hit506699 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 506699 [636308883,3304079118] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2164831184) (list_cover (Or.inl (by decide)) list_nil)))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin57221 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 636308883 + (sign S T 692980439 + (sign S T 3251560233 + (sign S T 3374299278 + 0)))) = 0 := by
  have ht : tracked 57221 [484730454,572244129,636308883,692980439,897843308,1208484428,1220855853,1865381508,3251560233,3374299278] := by
    intro S T H j hj
    exact hit57221 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 57221 [636308883,692980439,3251560233,3374299278] :=
    prune ht (list_cover (Or.inr force484730454) (list_cover (Or.inr force572244129) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force897843308) (list_cover (Or.inr force1208484428) (list_cover (Or.inr force1220855853) (list_cover (Or.inr force1865381508) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin58787 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1058273823 + (sign S T 1370560224 + 0)) = 0 := by
  have ht : tracked 58787 [197514569,300558323,365890394,1058273823,1370560224,1434510623,1623216893,2805844829] := by
    intro S T H j hj
    exact hit58787 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 58787 [1058273823,1370560224] :=
    prune ht (list_cover (Or.inr force197514569) (list_cover (Or.inr force300558323) (list_cover (Or.inr force365890394) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1434510623) (list_cover (Or.inr force1623216893) (list_cover (Or.inr force2805844829) list_nil))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin173249 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 2139177194 + (sign S T 3038884224 + 0)) = 0 := by
  have ht : tracked 173249 [110283128,1031473034,1051346723,2139177194,3038884224] := by
    intro S T H j hj
    exact hit173249 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 173249 [2139177194,3038884224] :=
    prune ht (list_cover (Or.inr force110283128) (list_cover (Or.inr force1031473034) (list_cover (Or.inr force1051346723) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil)))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin44053 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 180123489 + (sign S T 2889173273 + 0)) = 0 := by
  have ht : tracked 44053 [34538873,180123489,195640694,527955428,567470969,892118624,1644038183,1665821463,2151627398,2721673218,2889173273] := by
    intro S T H j hj
    exact hit44053 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 44053 [180123489,2889173273] :=
    prune ht (list_cover (Or.inr force34538873) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force195640694) (list_cover (Or.inr force527955428) (list_cover (Or.inr force567470969) (list_cover (Or.inr force892118624) (list_cover (Or.inr force1644038183) (list_cover (Or.inr force1665821463) (list_cover (Or.inr force2151627398) (list_cover (Or.inr force2721673218) (list_cover (Or.inl (by decide)) list_nil)))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin87293 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 440914859 + (sign S T 1044418559 + 0)) = 0 := by
  have ht : tracked 87293 [440914859,999899129,1044418559,1080463479,2434377909,2918854059,3270826524,3391116278] := by
    intro S T H j hj
    exact hit87293 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 87293 [440914859,1044418559] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force999899129) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1080463479) (list_cover (Or.inr force2434377909) (list_cover (Or.inr force2918854059) (list_cover (Or.inr force3270826524) (list_cover (Or.inr force3391116278) list_nil))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin83299 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 174820499 + (sign S T 1958335388 + (sign S T 2536458888 + (sign S T 2889173273 + 0)))) = 0 := by
  have ht : tracked 83299 [174820499,639740658,934119324,1230635324,1513823484,1672203323,1744673453,1958335388,1958697024,2536458888,2889173273] := by
    intro S T H j hj
    exact hit83299 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 83299 [174820499,1958335388,2536458888,2889173273] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force639740658) (list_cover (Or.inr force934119324) (list_cover (Or.inr force1230635324) (list_cover (Or.inr force1513823484) (list_cover (Or.inr force1672203323) (list_cover (Or.inr force1744673453) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1958697024) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil)))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin160583 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1233155354 + (sign S T 1394013798 + 0)) = 0 := by
  have ht : tracked 160583 [1233155354,1394013798,2028522953,2315760218,2469644454] := by
    intro S T H j hj
    exact hit160583 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 160583 [1233155354,1394013798] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2028522953) (list_cover (Or.inr force2315760218) (list_cover (Or.inr force2469644454) list_nil)))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin67079 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 3222189278 + (sign S T 3365903613 + 0)) = 0 := by
  have ht : tracked 67079 [299557248,931709744,1006820243,1084649864,1271782293,1602566823,2343637634,2857798169,3222189278,3365903613] := by
    intro S T H j hj
    exact hit67079 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 67079 [3222189278,3365903613] :=
    prune ht (list_cover (Or.inr force299557248) (list_cover (Or.inr force931709744) (list_cover (Or.inr force1006820243) (list_cover (Or.inr force1084649864) (list_cover (Or.inr force1271782293) (list_cover (Or.inr force1602566823) (list_cover (Or.inr force2343637634) (list_cover (Or.inr force2857798169) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) list_nil))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin58439 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 103366974 + (sign S T 830911058 + (sign S T 2405629818 + 0))) = 0 := by
  have ht : tracked 58439 [103366974,163325388,370725399,676361369,690758829,830911058,1072344033,1585730648,1832576984,1970046978,1978440728,2048429184,2311463123,2405629818,2733121974,2792517464,3299103689,3398449989] := by
    intro S T H j hj
    exact hit58439 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 58439 [103366974,830911058,2405629818] :=
    prune ht (list_cover (Or.inl (by decide)) (list_cover (Or.inr force163325388) (list_cover (Or.inr force370725399) (list_cover (Or.inr force676361369) (list_cover (Or.inr force690758829) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1072344033) (list_cover (Or.inr force1585730648) (list_cover (Or.inr force1832576984) (list_cover (Or.inr force1970046978) (list_cover (Or.inr force1978440728) (list_cover (Or.inr force2048429184) (list_cover (Or.inr force2311463123) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2733121974) (list_cover (Or.inr force2792517464) (list_cover (Or.inr force3299103689) (list_cover (Or.inr force3398449989) list_nil))))))))))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin34883 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 500517134 + (sign S T 867559683 + (sign S T 2813260034 + 0))) = 0 := by
  have ht : tracked 34883 [88343229,102835304,500517134,753244469,867559683,895551479,1029083603,1140604554,2063713383,2202094244,2341366433,2672754933,2678247194,2813260034,2907723198,3224514974,3395616089] := by
    intro S T H j hj
    exact hit34883 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 34883 [500517134,867559683,2813260034] :=
    prune ht (list_cover (Or.inr force88343229) (list_cover (Or.inr force102835304) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force753244469) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force895551479) (list_cover (Or.inr force1029083603) (list_cover (Or.inr force1140604554) (list_cover (Or.inr force2063713383) (list_cover (Or.inr force2202094244) (list_cover (Or.inr force2341366433) (list_cover (Or.inr force2672754933) (list_cover (Or.inr force2678247194) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2907723198) (list_cover (Or.inr force3224514974) (list_cover (Or.inr force3395616089) list_nil)))))))))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin34367 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 735950084 + (sign S T 785827604 + (sign S T 1432294238 + (sign S T 2553368463 + 0)))) = 0 := by
  have ht : tracked 34367 [268260584,548306264,712500108,735950084,785827604,962004528,1187704299,1253711624,1432294238,1465756014,1849486254,1879110608,1909605819,2392954989,2432568458,2484611778,2491760114,2553368463,2792815034,3025823294] := by
    intro S T H j hj
    exact hit34367 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 34367 [735950084,785827604,1432294238,2553368463] :=
    prune ht (list_cover (Or.inr force268260584) (list_cover (Or.inr force548306264) (list_cover (Or.inr force712500108) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force962004528) (list_cover (Or.inr force1187704299) (list_cover (Or.inr force1253711624) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1465756014) (list_cover (Or.inr force1849486254) (list_cover (Or.inr force1879110608) (list_cover (Or.inr force1909605819) (list_cover (Or.inr force2392954989) (list_cover (Or.inr force2432568458) (list_cover (Or.inr force2484611778) (list_cover (Or.inr force2491760114) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force2792815034) (list_cover (Or.inr force3025823294) list_nil))))))))))))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin60289 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 476663714 + (sign S T 893291079 + (sign S T 3055314908 + 0))) = 0 := by
  have ht : tracked 60289 [22687544,476663714,893291079,1212883068,1433540808,2079266373,2207621654,2373114959,2489804088,2560311843,3055314908,3146924274] := by
    intro S T H j hj
    exact hit60289 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 60289 [476663714,893291079,3055314908] :=
    prune ht (list_cover (Or.inr force22687544) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force1212883068) (list_cover (Or.inr force1433540808) (list_cover (Or.inr force2079266373) (list_cover (Or.inr force2207621654) (list_cover (Or.inr force2373114959) (list_cover (Or.inr force2489804088) (list_cover (Or.inr force2560311843) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3146924274) list_nil))))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin195089 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 1642786044 + (sign S T 3038884224 + 0)) = 0 := by
  have ht : tracked 195089 [6462104,49884359,270334929,283683573,1570295528,1642786044,3038884224,3375649134] := by
    intro S T H j hj
    exact hit195089 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 195089 [1642786044,3038884224] :=
    prune ht (list_cover (Or.inr force6462104) (list_cover (Or.inr force49884359) (list_cover (Or.inr force270334929) (list_cover (Or.inr force283683573) (list_cover (Or.inr force1570295528) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3375649134) list_nil))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 6400 in
lemma pin58099 {S T : Finset ℕ} (H : Hyp S T) :
    (sign S T 3055500018 + (sign S T 3094166868 + 0)) = 0 := by
  have ht : tracked 58099 [152846894,443051399,599949714,948892308,1189592534,1848206729,2208707093,2556429608,2835335823,3055500018,3094166868,3334317119] := by
    intro S T H j hj
    exact hit58099 checkedRows j (ForkCert.active H.hs H.ht hj)
  have hr : tracked 58099 [3055500018,3094166868] :=
    prune ht (list_cover (Or.inr force152846894) (list_cover (Or.inr force443051399) (list_cover (Or.inr force599949714) (list_cover (Or.inr force948892308) (list_cover (Or.inr force1189592534) (list_cover (Or.inr force1848206729) (list_cover (Or.inr force2208707093) (list_cover (Or.inr force2556429608) (list_cover (Or.inr force2835335823) (list_cover (Or.inl (by decide)) (list_cover (Or.inl (by decide)) (list_cover (Or.inr force3334317119) list_nil))))))))))))
  exact degree H (mem_Icc.mpr (by decide)) hr (by decide +kernel) (by decide +kernel)

end JD4
end
