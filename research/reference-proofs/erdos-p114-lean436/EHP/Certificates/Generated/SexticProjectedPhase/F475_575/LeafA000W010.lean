module

public import EHP.Certificates.Generated.SexticProjectedPhase.F475_575.RowsA000W010I224
public import EHP.Certificates.Generated.SexticProjectedPhase.F475_575.RowsA000W010I240
public import EHP.Certificates.Generated.SexticProjectedPhase.F475_575.MassA000W010I24
public import EHP.Certificates.Generated.SexticProjectedPhase.F475_575.MassA000W010I28

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F475_575
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem rowsA000W010B000T032 : Rows grid tA000W010 0 10 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA000W010I000 blockA000W010I016

private theorem rowsA000W010B032T064 : Rows grid tA000W010 0 10 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA000W010I032 blockA000W010I048

private theorem rowsA000W010B064T096 : Rows grid tA000W010 0 10 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA000W010I064 blockA000W010I080

private theorem rowsA000W010B096T128 : Rows grid tA000W010 0 10 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA000W010I096 blockA000W010I112

private theorem rowsA000W010B128T160 : Rows grid tA000W010 0 10 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA000W010I128 blockA000W010I144

private theorem rowsA000W010B160T192 : Rows grid tA000W010 0 10 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA000W010I160 blockA000W010I176

private theorem rowsA000W010B192T224 : Rows grid tA000W010 0 10 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA000W010I192 blockA000W010I208

private theorem rowsA000W010B224T256 : Rows grid tA000W010 0 10 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA000W010I224 blockA000W010I240

private theorem rowsA000W010B000T064 : Rows grid tA000W010 0 10 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA000W010B000T032 rowsA000W010B032T064

private theorem rowsA000W010B064T128 : Rows grid tA000W010 0 10 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA000W010B064T096 rowsA000W010B096T128

private theorem rowsA000W010B128T192 : Rows grid tA000W010 0 10 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA000W010B128T160 rowsA000W010B160T192

private theorem rowsA000W010B192T256 : Rows grid tA000W010 0 10 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA000W010B192T224 rowsA000W010B224T256

private theorem rowsA000W010B000T128 : Rows grid tA000W010 0 10 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA000W010B000T064 rowsA000W010B064T128

private theorem rowsA000W010B128T256 : Rows grid tA000W010 0 10 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA000W010B128T192 rowsA000W010B192T256

theorem rowsA000W010 : Rows grid tA000W010 0 10 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA000W010B000T128 rowsA000W010B128T256

private theorem allMassA000W010 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA000W010 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA000W010I00
  · exact massA000W010I01
  · exact massA000W010I02
  · exact massA000W010I03
  · exact massA000W010I04
  · exact massA000W010I05
  · exact massA000W010I06
  · exact massA000W010I07
  · exact massA000W010I08
  · exact massA000W010I09
  · exact massA000W010I10
  · exact massA000W010I11
  · exact massA000W010I12
  · exact massA000W010I13
  · exact massA000W010I14
  · exact massA000W010I15
  · exact massA000W010I16
  · exact massA000W010I17
  · exact massA000W010I18
  · exact massA000W010I19
  · exact massA000W010I20
  · exact massA000W010I21
  · exact massA000W010I22
  · exact massA000W010I23
  · exact massA000W010I24
  · exact massA000W010I25
  · exact massA000W010I26
  · exact massA000W010I27
  · exact massA000W010I28
  · exact massA000W010I29
  · exact massA000W010I30
  · exact massA000W010I31

theorem leafA000W010 : Covered grid 7615 0 10 :=
  .leaf 0 10 (by decide) tA000W010 (by decide) (by decide) rowsA000W010
    32 8 (by decide) (by decide) allMassA000W010

end EHP.Certificates.SexticProjectedPhase.F475_575
