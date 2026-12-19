module

public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.RowsA000W021I224
public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.RowsA000W021I240
public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.MassA000W021I24
public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.MassA000W021I28

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem rowsA000W021B000T032 : Rows grid tA000W021 0 21 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA000W021I000 blockA000W021I016

private theorem rowsA000W021B032T064 : Rows grid tA000W021 0 21 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA000W021I032 blockA000W021I048

private theorem rowsA000W021B064T096 : Rows grid tA000W021 0 21 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA000W021I064 blockA000W021I080

private theorem rowsA000W021B096T128 : Rows grid tA000W021 0 21 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA000W021I096 blockA000W021I112

private theorem rowsA000W021B128T160 : Rows grid tA000W021 0 21 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA000W021I128 blockA000W021I144

private theorem rowsA000W021B160T192 : Rows grid tA000W021 0 21 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA000W021I160 blockA000W021I176

private theorem rowsA000W021B192T224 : Rows grid tA000W021 0 21 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA000W021I192 blockA000W021I208

private theorem rowsA000W021B224T256 : Rows grid tA000W021 0 21 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA000W021I224 blockA000W021I240

private theorem rowsA000W021B000T064 : Rows grid tA000W021 0 21 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA000W021B000T032 rowsA000W021B032T064

private theorem rowsA000W021B064T128 : Rows grid tA000W021 0 21 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA000W021B064T096 rowsA000W021B096T128

private theorem rowsA000W021B128T192 : Rows grid tA000W021 0 21 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA000W021B128T160 rowsA000W021B160T192

private theorem rowsA000W021B192T256 : Rows grid tA000W021 0 21 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA000W021B192T224 rowsA000W021B224T256

private theorem rowsA000W021B000T128 : Rows grid tA000W021 0 21 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA000W021B000T064 rowsA000W021B064T128

private theorem rowsA000W021B128T256 : Rows grid tA000W021 0 21 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA000W021B128T192 rowsA000W021B192T256

theorem rowsA000W021 : Rows grid tA000W021 0 21 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA000W021B000T128 rowsA000W021B128T256

private theorem allMassA000W021 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA000W021 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA000W021I00
  · exact massA000W021I01
  · exact massA000W021I02
  · exact massA000W021I03
  · exact massA000W021I04
  · exact massA000W021I05
  · exact massA000W021I06
  · exact massA000W021I07
  · exact massA000W021I08
  · exact massA000W021I09
  · exact massA000W021I10
  · exact massA000W021I11
  · exact massA000W021I12
  · exact massA000W021I13
  · exact massA000W021I14
  · exact massA000W021I15
  · exact massA000W021I16
  · exact massA000W021I17
  · exact massA000W021I18
  · exact massA000W021I19
  · exact massA000W021I20
  · exact massA000W021I21
  · exact massA000W021I22
  · exact massA000W021I23
  · exact massA000W021I24
  · exact massA000W021I25
  · exact massA000W021I26
  · exact massA000W021I27
  · exact massA000W021I28
  · exact massA000W021I29
  · exact massA000W021I30
  · exact massA000W021I31

theorem leafA000W021 : Covered grid 7615 0 21 :=
  .leaf 0 21 (by decide) tA000W021 (by decide) (by decide) rowsA000W021
    32 8 (by decide) (by decide) allMassA000W021

end EHP.Certificates.SexticProjectedPhase.F200_350
