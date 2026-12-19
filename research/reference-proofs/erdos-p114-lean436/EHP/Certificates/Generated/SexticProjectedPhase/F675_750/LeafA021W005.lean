module

public import EHP.Certificates.Generated.SexticProjectedPhase.F675_750.RowsA021W005I224
public import EHP.Certificates.Generated.SexticProjectedPhase.F675_750.RowsA021W005I240
public import EHP.Certificates.Generated.SexticProjectedPhase.F675_750.MassA021W005I24
public import EHP.Certificates.Generated.SexticProjectedPhase.F675_750.MassA021W005I28

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem rowsA021W005B000T032 : Rows grid tA021W005 21 5 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA021W005I000 blockA021W005I016

private theorem rowsA021W005B032T064 : Rows grid tA021W005 21 5 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA021W005I032 blockA021W005I048

private theorem rowsA021W005B064T096 : Rows grid tA021W005 21 5 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA021W005I064 blockA021W005I080

private theorem rowsA021W005B096T128 : Rows grid tA021W005 21 5 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA021W005I096 blockA021W005I112

private theorem rowsA021W005B128T160 : Rows grid tA021W005 21 5 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA021W005I128 blockA021W005I144

private theorem rowsA021W005B160T192 : Rows grid tA021W005 21 5 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA021W005I160 blockA021W005I176

private theorem rowsA021W005B192T224 : Rows grid tA021W005 21 5 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA021W005I192 blockA021W005I208

private theorem rowsA021W005B224T256 : Rows grid tA021W005 21 5 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA021W005I224 blockA021W005I240

private theorem rowsA021W005B000T064 : Rows grid tA021W005 21 5 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA021W005B000T032 rowsA021W005B032T064

private theorem rowsA021W005B064T128 : Rows grid tA021W005 21 5 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA021W005B064T096 rowsA021W005B096T128

private theorem rowsA021W005B128T192 : Rows grid tA021W005 21 5 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA021W005B128T160 rowsA021W005B160T192

private theorem rowsA021W005B192T256 : Rows grid tA021W005 21 5 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA021W005B192T224 rowsA021W005B224T256

private theorem rowsA021W005B000T128 : Rows grid tA021W005 21 5 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA021W005B000T064 rowsA021W005B064T128

private theorem rowsA021W005B128T256 : Rows grid tA021W005 21 5 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA021W005B128T192 rowsA021W005B192T256

theorem rowsA021W005 : Rows grid tA021W005 21 5 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA021W005B000T128 rowsA021W005B128T256

private theorem allMassA021W005 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA021W005 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA021W005I00
  · exact massA021W005I01
  · exact massA021W005I02
  · exact massA021W005I03
  · exact massA021W005I04
  · exact massA021W005I05
  · exact massA021W005I06
  · exact massA021W005I07
  · exact massA021W005I08
  · exact massA021W005I09
  · exact massA021W005I10
  · exact massA021W005I11
  · exact massA021W005I12
  · exact massA021W005I13
  · exact massA021W005I14
  · exact massA021W005I15
  · exact massA021W005I16
  · exact massA021W005I17
  · exact massA021W005I18
  · exact massA021W005I19
  · exact massA021W005I20
  · exact massA021W005I21
  · exact massA021W005I22
  · exact massA021W005I23
  · exact massA021W005I24
  · exact massA021W005I25
  · exact massA021W005I26
  · exact massA021W005I27
  · exact massA021W005I28
  · exact massA021W005I29
  · exact massA021W005I30
  · exact massA021W005I31

theorem leafA021W005 : Covered grid 7615 21 5 :=
  .leaf 21 5 (by decide) tA021W005 (by decide) (by decide) rowsA021W005
    32 8 (by decide) (by decide) allMassA021W005

end EHP.Certificates.SexticProjectedPhase.F675_750
