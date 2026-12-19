module

public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.RowsA037W006I224
public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.RowsA037W006I240
public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.MassA037W006I24
public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.MassA037W006I28

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem rowsA037W006B000T032 : Rows grid tA037W006 37 6 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA037W006I000 blockA037W006I016

private theorem rowsA037W006B032T064 : Rows grid tA037W006 37 6 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA037W006I032 blockA037W006I048

private theorem rowsA037W006B064T096 : Rows grid tA037W006 37 6 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA037W006I064 blockA037W006I080

private theorem rowsA037W006B096T128 : Rows grid tA037W006 37 6 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA037W006I096 blockA037W006I112

private theorem rowsA037W006B128T160 : Rows grid tA037W006 37 6 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA037W006I128 blockA037W006I144

private theorem rowsA037W006B160T192 : Rows grid tA037W006 37 6 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA037W006I160 blockA037W006I176

private theorem rowsA037W006B192T224 : Rows grid tA037W006 37 6 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA037W006I192 blockA037W006I208

private theorem rowsA037W006B224T256 : Rows grid tA037W006 37 6 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA037W006I224 blockA037W006I240

private theorem rowsA037W006B000T064 : Rows grid tA037W006 37 6 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA037W006B000T032 rowsA037W006B032T064

private theorem rowsA037W006B064T128 : Rows grid tA037W006 37 6 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA037W006B064T096 rowsA037W006B096T128

private theorem rowsA037W006B128T192 : Rows grid tA037W006 37 6 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA037W006B128T160 rowsA037W006B160T192

private theorem rowsA037W006B192T256 : Rows grid tA037W006 37 6 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA037W006B192T224 rowsA037W006B224T256

private theorem rowsA037W006B000T128 : Rows grid tA037W006 37 6 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA037W006B000T064 rowsA037W006B064T128

private theorem rowsA037W006B128T256 : Rows grid tA037W006 37 6 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA037W006B128T192 rowsA037W006B192T256

theorem rowsA037W006 : Rows grid tA037W006 37 6 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA037W006B000T128 rowsA037W006B128T256

private theorem allMassA037W006 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA037W006 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA037W006I00
  · exact massA037W006I01
  · exact massA037W006I02
  · exact massA037W006I03
  · exact massA037W006I04
  · exact massA037W006I05
  · exact massA037W006I06
  · exact massA037W006I07
  · exact massA037W006I08
  · exact massA037W006I09
  · exact massA037W006I10
  · exact massA037W006I11
  · exact massA037W006I12
  · exact massA037W006I13
  · exact massA037W006I14
  · exact massA037W006I15
  · exact massA037W006I16
  · exact massA037W006I17
  · exact massA037W006I18
  · exact massA037W006I19
  · exact massA037W006I20
  · exact massA037W006I21
  · exact massA037W006I22
  · exact massA037W006I23
  · exact massA037W006I24
  · exact massA037W006I25
  · exact massA037W006I26
  · exact massA037W006I27
  · exact massA037W006I28
  · exact massA037W006I29
  · exact massA037W006I30
  · exact massA037W006I31

theorem leafA037W006 : Covered grid 7615 37 6 :=
  .leaf 37 6 (by decide) tA037W006 (by decide) (by decide) rowsA037W006
    32 8 (by decide) (by decide) allMassA037W006

end EHP.Certificates.SexticProjectedPhase.F575_675
