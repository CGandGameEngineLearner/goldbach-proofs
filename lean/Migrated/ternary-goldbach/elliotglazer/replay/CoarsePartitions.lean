import SweepTransfer
import CoarseData00
import CoarseData01
import CoarseData02
import CoarseData03
import CoarseData04
import CoarseData05
import CoarseData06
import CoarseData07
import CoarseData08
import CoarseData09
import CoarseData10
import CoarseData11
import CoarseData12
import CoarseData13
import CoarseData14
import CoarseData15
import CoarseData16
open GoldbachBoxes
namespace GoldbachBoxes.Coarse
namespace Slab00
def rows := CoarseData00.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData00.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤3542792684) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 27049498561804880539) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData00.checked) hq hq hQ ht hc

#print axioms partition
end Slab00
namespace Slab01
def rows := CoarseData01.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData01.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤3574915026) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 29643620947247761395) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData01.checked) hq hq hQ ht hc

#print axioms partition
end Slab01
namespace Slab02
def rows := CoarseData02.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData02.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤3639814528) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 35926344640661350197) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData02.checked) hq hq hQ ht hc

#print axioms partition
end Slab02
namespace Slab03
def rows := CoarseData03.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData03.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤3772260428) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 52771936341614418847) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData03.checked) hq hq hQ ht hc

#print axioms partition
end Slab03
namespace Slab04
def rows := CoarseData04.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData04.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤3908288455) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 76152496461626325065) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData04.checked) hq hq hQ ht hc

#print axioms partition
end Slab04
namespace Slab05
def rows := CoarseData05.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData05.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤4047962620) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 109926583955950617590) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData05.checked) hq hq hQ ht hc

#print axioms partition
end Slab05
namespace Slab06
def rows := CoarseData06.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData06.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤22336062229) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 22751767460671157288) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData06.checked) hq hq hQ ht hc

#print axioms partition
end Slab06
namespace Slab07
def rows := CoarseData07.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData07.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤22638164831) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 26222452369949954841) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData07.checked) hq hq hQ ht hc

#print axioms partition
end Slab07
namespace Slab08
def rows := CoarseData08.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData08.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤23251553197) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 35307223535468829677) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData08.checked) hq hq hQ ht hc

#print axioms partition
end Slab08
namespace Slab09
def rows := CoarseData09.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData09.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤24515639428) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 64018066534978652354) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData09.checked) hq hq hQ ht hc

#print axioms partition
end Slab09
namespace Slab10
def rows := CoarseData10.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData10.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤27197722408) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 210576921509155654321) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData10.checked) hq hq hQ ht hc

#print axioms partition
end Slab10
namespace Slab11
def rows := CoarseData11.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData11.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤30094080612) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 658295574802958250626) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData11.checked) hq hq hQ ht hc

#print axioms partition
end Slab11
namespace Slab12
def rows := CoarseData12.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData12.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤33215833611) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 2063345084212930362373) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData12.checked) hq hq hQ ht hc

#print axioms partition
end Slab12
namespace Slab13
def rows := CoarseData13.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData13.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤36574382275) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 6483466427706114074832) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData13.checked) hq hq hQ ht hc

#print axioms partition
end Slab13
namespace Slab14
def rows := CoarseData14.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData14.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤40181408769) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 20420900907074360666815) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData14.checked) hq hq hQ ht hc

#print axioms partition
end Slab14
namespace Slab15
def rows := CoarseData15.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData15.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤44048876558) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 64465330514098328038126) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData15.checked) hq hq hQ ht hc

#print axioms partition
end Slab15
namespace Slab16
def rows := CoarseData16.rows.map GoldbachSweep.Row.box
def meshSize := CoarseData16.meshSize
theorem partition {q : ℕ} {t : ℝ} (hq : 0<q) (hQ : q≤48189030400) (ht : 0≤t) (hc : (q:ℝ)*t ≤ 203946384831388065718667) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t :=
  checkSlices_sound _ (GoldbachSweep.spans_transfer _ CoarseData16.checked) hq hq hQ ht hc

#print axioms partition
end Slab16
end GoldbachBoxes.Coarse
