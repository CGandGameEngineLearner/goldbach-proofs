module

public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.RowsA021W022I224
public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.RowsA021W022I240
public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.MassA021W022I24
public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.MassA021W022I28

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem rowsA021W022B000T032 : Rows grid tA021W022 21 22 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA021W022I000 blockA021W022I016

private theorem rowsA021W022B032T064 : Rows grid tA021W022 21 22 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA021W022I032 blockA021W022I048

private theorem rowsA021W022B064T096 : Rows grid tA021W022 21 22 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA021W022I064 blockA021W022I080

private theorem rowsA021W022B096T128 : Rows grid tA021W022 21 22 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA021W022I096 blockA021W022I112

private theorem rowsA021W022B128T160 : Rows grid tA021W022 21 22 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA021W022I128 blockA021W022I144

private theorem rowsA021W022B160T192 : Rows grid tA021W022 21 22 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA021W022I160 blockA021W022I176

private theorem rowsA021W022B192T224 : Rows grid tA021W022 21 22 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA021W022I192 blockA021W022I208

private theorem rowsA021W022B224T256 : Rows grid tA021W022 21 22 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA021W022I224 blockA021W022I240

private theorem rowsA021W022B000T064 : Rows grid tA021W022 21 22 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA021W022B000T032 rowsA021W022B032T064

private theorem rowsA021W022B064T128 : Rows grid tA021W022 21 22 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA021W022B064T096 rowsA021W022B096T128

private theorem rowsA021W022B128T192 : Rows grid tA021W022 21 22 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA021W022B128T160 rowsA021W022B160T192

private theorem rowsA021W022B192T256 : Rows grid tA021W022 21 22 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA021W022B192T224 rowsA021W022B224T256

private theorem rowsA021W022B000T128 : Rows grid tA021W022 21 22 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA021W022B000T064 rowsA021W022B064T128

private theorem rowsA021W022B128T256 : Rows grid tA021W022 21 22 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA021W022B128T192 rowsA021W022B192T256

theorem rowsA021W022 : Rows grid tA021W022 21 22 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA021W022B000T128 rowsA021W022B128T256

private theorem allMassA021W022 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA021W022 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA021W022I00
  · exact massA021W022I01
  · exact massA021W022I02
  · exact massA021W022I03
  · exact massA021W022I04
  · exact massA021W022I05
  · exact massA021W022I06
  · exact massA021W022I07
  · exact massA021W022I08
  · exact massA021W022I09
  · exact massA021W022I10
  · exact massA021W022I11
  · exact massA021W022I12
  · exact massA021W022I13
  · exact massA021W022I14
  · exact massA021W022I15
  · exact massA021W022I16
  · exact massA021W022I17
  · exact massA021W022I18
  · exact massA021W022I19
  · exact massA021W022I20
  · exact massA021W022I21
  · exact massA021W022I22
  · exact massA021W022I23
  · exact massA021W022I24
  · exact massA021W022I25
  · exact massA021W022I26
  · exact massA021W022I27
  · exact massA021W022I28
  · exact massA021W022I29
  · exact massA021W022I30
  · exact massA021W022I31

theorem leafA021W022 : Covered grid 7615 21 22 :=
  .leaf 21 22 (by decide) tA021W022 (by decide) (by decide) rowsA021W022
    32 8 (by decide) (by decide) allMassA021W022

end EHP.Certificates.SexticProjectedPhase.F200_350
