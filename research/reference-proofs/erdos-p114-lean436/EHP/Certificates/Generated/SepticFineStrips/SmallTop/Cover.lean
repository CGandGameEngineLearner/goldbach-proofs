module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles028
public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles029
public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles030
public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles031

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box000000 : Box 0 73 0 64 := .low _ box0000000 box0000001

theorem box000001 : Box 73 73 0 64 := .low _ box0000010 box0000011

theorem box00000 : Box 0 146 0 64 := .top _ box000000 box000001

theorem box000010 : Box 0 73 64 64 := .low _ box0000100 box0000101

theorem box000011 : Box 73 73 64 64 := .low _ box0000110 box0000111

theorem box00001 : Box 0 146 64 64 := .top _ box000010 box000011

theorem box0000 : Box 0 146 0 128 := .low _ box00000 box00001

theorem box0001001 : Box 146 73 32 32 := .top _ box00010010 box00010011

theorem box000100 : Box 146 73 0 64 := .low _ box0001000 box0001001

theorem box0001011 : Box 219 74 32 32 := .top _ box00010110 box00010111

theorem box000101 : Box 219 74 0 64 := .low _ box0001010 box0001011

theorem box00010 : Box 146 147 0 64 := .top _ box000100 box000101

theorem box000110 : Box 146 73 64 64 := .low _ box0001100 box0001101

theorem box0001110 : Box 219 74 64 32 := .top _ box00011100 box00011101

theorem box000111 : Box 219 74 64 64 := .low _ box0001110 box0001111

theorem box00011 : Box 146 147 64 64 := .top _ box000110 box000111

theorem box0001 : Box 146 147 0 128 := .low _ box00010 box00011

theorem box000 : Box 0 293 0 128 := .top _ box0000 box0001

theorem box001000 : Box 0 146 128 32 := .top _ box0010000 box0010001

theorem box0010010 : Box 0 73 160 32 := .top _ box00100100 box00100101

theorem box001001 : Box 0 146 160 32 := .top _ box0010010 box0010011

theorem box00100 : Box 0 146 128 64 := .low _ box001000 box001001

theorem box00101001 : Box 36 37 192 32 := .low _ box001010010 box001010011

theorem box0010100 : Box 0 73 192 32 := .top _ box00101000 box00101001

theorem box00101010 : Box 73 36 192 32 := .low _ box001010100 box001010101

theorem box00101011 : Box 109 37 192 32 := .low _ box001010110 box001010111

theorem box0010101 : Box 73 73 192 32 := .top _ box00101010 box00101011

theorem box001010 : Box 0 146 192 32 := .top _ box0010100 box0010101

theorem box0010110 : Box 0 73 224 32 := .top _ box00101100 box00101101

theorem box00101111 : Box 109 37 224 32 := .low _ box001011110 box001011111

theorem box0010111 : Box 73 73 224 32 := .top _ box00101110 box00101111

theorem box001011 : Box 0 146 224 32 := .top _ box0010110 box0010111

theorem box00101 : Box 0 146 192 64 := .low _ box001010 box001011

theorem box0010 : Box 0 146 128 128 := .low _ box00100 box00101

theorem box001100 : Box 146 147 128 32 := .top _ box0011000 box0011001

theorem box001101 : Box 146 147 160 32 := .top _ box0011010 box0011011

theorem box00110 : Box 146 147 128 64 := .low _ box001100 box001101

theorem box00111000 : Box 146 36 192 32 := .low _ box001110000 box001110001

theorem box0011100 : Box 146 73 192 32 := .top _ box00111000 box00111001

theorem box00111010 : Box 146 73 224 16 := .top _ box001110100 box001110101

theorem box00111011 : Box 146 73 240 16 := .top _ box001110110 box001110111

theorem box0011101 : Box 146 73 224 32 := .low _ box00111010 box00111011

theorem box001110 : Box 146 73 192 64 := .low _ box0011100 box0011101

theorem box0011110 : Box 219 74 192 32 := .top _ box00111100 box00111101

theorem box00111110 : Box 219 37 224 32 := .low _ box001111100 box001111101

theorem box00111111 : Box 256 37 224 32 := .low _ box001111110 box001111111

theorem box0011111 : Box 219 74 224 32 := .top _ box00111110 box00111111

theorem box001111 : Box 219 74 192 64 := .low _ box0011110 box0011111

theorem box00111 : Box 146 147 192 64 := .top _ box001110 box001111

theorem box0011 : Box 146 147 128 128 := .low _ box00110 box00111

theorem box001 : Box 0 293 128 128 := .top _ box0010 box0011

theorem box00 : Box 0 293 0 256 := .low _ box000 box001

theorem box0100001 : Box 73 73 256 32 := .top _ box01000010 box01000011

theorem box010000 : Box 0 146 256 32 := .top _ box0100000 box0100001

theorem box0100011 : Box 73 73 288 32 := .top _ box01000110 box01000111

theorem box010001 : Box 0 146 288 32 := .top _ box0100010 box0100011

theorem box01000 : Box 0 146 256 64 := .low _ box010000 box010001

theorem box0100100 : Box 0 73 320 32 := .top _ box01001000 box01001001

theorem box01001010 : Box 0 36 352 32 := .low _ box010010100 box010010101

theorem box0100101 : Box 0 73 352 32 := .top _ box01001010 box01001011

theorem box010010 : Box 0 73 320 64 := .low _ box0100100 box0100101

theorem box0100110 : Box 73 73 320 32 := .top _ box01001100 box01001101

theorem box0100111 : Box 73 73 352 32 := .top _ box01001110 box01001111

theorem box010011 : Box 73 73 320 64 := .low _ box0100110 box0100111

theorem box01001 : Box 0 146 320 64 := .top _ box010010 box010011

theorem box0100 : Box 0 146 256 128 := .low _ box01000 box01001

theorem box0101000 : Box 146 73 256 32 := .top _ box01010000 box01010001

theorem box01010010 : Box 219 37 256 32 := .low _ box010100100 box010100101

theorem box01010011 : Box 256 37 256 32 := .low _ box010100110 box010100111

theorem box0101001 : Box 219 74 256 32 := .top _ box01010010 box01010011

theorem box010100 : Box 146 147 256 32 := .top _ box0101000 box0101001

theorem box0101010 : Box 146 73 288 32 := .low _ box01010100 box01010101

theorem box0101011 : Box 219 74 288 32 := .low _ box01010110 box01010111

theorem box010101 : Box 146 147 288 32 := .top _ box0101010 box0101011

theorem box01010 : Box 146 147 256 64 := .low _ box010100 box010101

theorem box0101100 : Box 146 73 320 32 := .top _ box01011000 box01011001

theorem box0101101 : Box 146 73 352 32 := .top _ box01011010 box01011011

theorem box010110 : Box 146 73 320 64 := .low _ box0101100 box0101101

theorem box0101110 : Box 219 74 320 32 := .top _ box01011100 box01011101

theorem box0101111 : Box 219 74 352 32 := .top _ box01011110 box01011111

theorem box010111 : Box 219 74 320 64 := .low _ box0101110 box0101111

theorem box01011 : Box 146 147 320 64 := .top _ box010110 box010111

theorem box0101 : Box 146 147 256 128 := .low _ box01010 box01011

theorem box010 : Box 0 293 256 128 := .top _ box0100 box0101

theorem box011000000 : Box 0 36 384 16 := .low _ box0110000000 box0110000001

theorem box01100000 : Box 0 73 384 16 := .top _ box011000000 box011000001

theorem box011000011 : Box 36 37 400 16 := .low _ box0110000110 box0110000111

theorem box01100001 : Box 0 73 400 16 := .top _ box011000010 box011000011

theorem box0110000 : Box 0 73 384 32 := .low _ box01100000 box01100001

theorem box011000101 : Box 73 36 400 16 := .low _ box0110001010 box0110001011

theorem box01100010 : Box 73 36 384 32 := .low _ box011000100 box011000101

theorem box01100011 : Box 109 37 384 32 := .low _ box011000110 box011000111

theorem box0110001 : Box 73 73 384 32 := .top _ box01100010 box01100011

theorem box011000 : Box 0 146 384 32 := .top _ box0110000 box0110001

theorem box01100100 : Box 0 73 416 16 := .top _ box011001000 box011001001

theorem box01100101 : Box 0 73 432 16 := .top _ box011001010 box011001011

theorem box0110010 : Box 0 73 416 32 := .low _ box01100100 box01100101

theorem box01100110 : Box 73 73 416 16 := .top _ box011001100 box011001101

theorem box01100111 : Box 73 73 432 16 := .top _ box011001110 box011001111

theorem box0110011 : Box 73 73 416 32 := .low _ box01100110 box01100111

theorem box011001 : Box 0 146 416 32 := .top _ box0110010 box0110011

theorem box01100 : Box 0 146 384 64 := .low _ box011000 box011001

theorem box01101000 : Box 146 36 384 32 := .low _ box011010000 box011010001

theorem box01101001 : Box 182 37 384 32 := .low _ box011010010 box011010011

theorem box0110100 : Box 146 73 384 32 := .top _ box01101000 box01101001

theorem box0110101 : Box 219 74 384 32 := .top _ box01101010 box01101011

theorem box011010 : Box 146 147 384 32 := .top _ box0110100 box0110101

theorem box01101100 : Box 146 73 416 16 := .top _ box011011000 box011011001

theorem box01101101 : Box 146 73 432 16 := .top _ box011011010 box011011011

theorem box0110110 : Box 146 73 416 32 := .low _ box01101100 box01101101

theorem box01101110 : Box 219 74 416 16 := .top _ box011011100 box011011101

theorem box01101111 : Box 219 74 432 16 := .top _ box011011110 box011011111

theorem box0110111 : Box 219 74 416 32 := .low _ box01101110 box01101111

theorem box011011 : Box 146 147 416 32 := .top _ box0110110 box0110111

theorem box01101 : Box 146 147 384 64 := .low _ box011010 box011011

theorem box0110 : Box 0 293 384 64 := .top _ box01100 box01101

theorem box01110000 : Box 0 73 448 16 := .top _ box011100000 box011100001

theorem box01110001 : Box 0 73 464 16 := .top _ box011100010 box011100011

theorem box0111000 : Box 0 73 448 32 := .low _ box01110000 box01110001

theorem box0111001 : Box 0 73 480 32 := .top _ box01110010 box01110011

theorem box011100 : Box 0 73 448 64 := .low _ box0111000 box0111001

theorem box01110100 : Box 73 73 448 16 := .top _ box011101000 box011101001

theorem box01110101 : Box 73 73 464 16 := .top _ box011101010 box011101011

theorem box0111010 : Box 73 73 448 32 := .low _ box01110100 box01110101

theorem box0111011 : Box 73 73 480 32 := .top _ box01110110 box01110111

theorem box011101 : Box 73 73 448 64 := .low _ box0111010 box0111011

theorem box01110 : Box 0 146 448 64 := .top _ box011100 box011101

theorem box01111000 : Box 146 73 448 16 := .top _ box011110000 box011110001

theorem box011110011 : Box 182 37 464 16 := .top _ box0111100110 box0111100111

theorem box01111001 : Box 146 73 464 16 := .top _ box011110010 box011110011

theorem box0111100 : Box 146 73 448 32 := .low _ box01111000 box01111001

theorem box01111010 : Box 146 36 480 32 := .low _ box011110100 box011110101

theorem box01111011 : Box 182 37 480 32 := .low _ box011110110 box011110111

theorem box0111101 : Box 146 73 480 32 := .top _ box01111010 box01111011

theorem box011110 : Box 146 73 448 64 := .low _ box0111100 box0111101

theorem box01111100 : Box 219 74 448 16 := .top _ box011111000 box011111001

theorem box011111010 : Box 219 37 464 16 := .low _ box0111110100 box0111110101

theorem box011111011 : Box 256 37 464 16 := .low _ box0111110110 box0111110111

theorem box01111101 : Box 219 74 464 16 := .top _ box011111010 box011111011

theorem box0111110 : Box 219 74 448 32 := .low _ box01111100 box01111101

theorem box01111110 : Box 219 37 480 32 := .low _ box011111100 box011111101

theorem box011111110 : Box 256 37 480 16 := .low _ box0111111100 box0111111101

theorem box01111111 : Box 256 37 480 32 := .low _ box011111110 box011111111

theorem box0111111 : Box 219 74 480 32 := .top _ box01111110 box01111111

theorem box011111 : Box 219 74 448 64 := .low _ box0111110 box0111111

theorem box01111 : Box 146 147 448 64 := .top _ box011110 box011111

theorem box0111 : Box 0 293 448 64 := .top _ box01110 box01111

theorem box011 : Box 0 293 384 128 := .low _ box0110 box0111

theorem box01 : Box 0 293 256 256 := .low _ box010 box011

theorem box0 : Box 0 293 0 512 := .low _ box00 box01

theorem box1000000 : Box 0 73 512 32 := .top _ box10000000 box10000001

theorem box1000001 : Box 0 73 544 32 := .top _ box10000010 box10000011

theorem box100000 : Box 0 73 512 64 := .low _ box1000000 box1000001

theorem box1000010 : Box 73 73 512 32 := .top _ box10000100 box10000101

theorem box1000011 : Box 73 73 544 32 := .top _ box10000110 box10000111

theorem box100001 : Box 73 73 512 64 := .low _ box1000010 box1000011

theorem box10000 : Box 0 146 512 64 := .top _ box100000 box100001

theorem box10001001 : Box 0 73 592 16 := .top _ box100010010 box100010011

theorem box1000100 : Box 0 73 576 32 := .low _ box10001000 box10001001

theorem box1000101 : Box 73 73 576 32 := .top _ box10001010 box10001011

theorem box100010 : Box 0 146 576 32 := .top _ box1000100 box1000101

theorem box10001100 : Box 0 73 608 16 := .top _ box100011000 box100011001

theorem box10001101 : Box 0 73 624 16 := .top _ box100011010 box100011011

theorem box1000110 : Box 0 73 608 32 := .low _ box10001100 box10001101

theorem box10001110 : Box 73 36 608 32 := .low _ box100011100 box100011101

theorem box10001111 : Box 109 37 608 32 := .low _ box100011110 box100011111

theorem box1000111 : Box 73 73 608 32 := .top _ box10001110 box10001111

theorem box100011 : Box 0 146 608 32 := .top _ box1000110 box1000111

theorem box10001 : Box 0 146 576 64 := .low _ box100010 box100011

theorem box1000 : Box 0 146 512 128 := .low _ box10000 box10001

theorem box1001000 : Box 146 73 512 32 := .top _ box10010000 box10010001

theorem box1001001 : Box 146 73 544 32 := .top _ box10010010 box10010011

theorem box100100 : Box 146 73 512 64 := .low _ box1001000 box1001001

theorem box1001010 : Box 219 74 512 32 := .top _ box10010100 box10010101

theorem box100101 : Box 219 74 512 64 := .low _ box1001010 box1001011

theorem box10010 : Box 146 147 512 64 := .top _ box100100 box100101

theorem box1001100 : Box 146 73 576 32 := .top _ box10011000 box10011001

theorem box1001101 : Box 146 73 608 32 := .top _ box10011010 box10011011

theorem box100110 : Box 146 73 576 64 := .low _ box1001100 box1001101

theorem box1001111 : Box 219 74 608 32 := .top _ box10011110 box10011111

theorem box100111 : Box 219 74 576 64 := .low _ box1001110 box1001111

theorem box10011 : Box 146 147 576 64 := .top _ box100110 box100111

theorem box1001 : Box 146 147 512 128 := .low _ box10010 box10011

theorem box100 : Box 0 293 512 128 := .top _ box1000 box1001

theorem box10100000 : Box 0 36 640 32 := .low _ box101000000 box101000001

theorem box10100001 : Box 36 37 640 32 := .low _ box101000010 box101000011

theorem box1010000 : Box 0 73 640 32 := .top _ box10100000 box10100001

theorem box1010001 : Box 0 73 672 32 := .top _ box10100010 box10100011

theorem box101000 : Box 0 73 640 64 := .low _ box1010000 box1010001

theorem box10100100 : Box 73 36 640 32 := .low _ box101001000 box101001001

theorem box10100101 : Box 109 37 640 32 := .low _ box101001010 box101001011

theorem box1010010 : Box 73 73 640 32 := .top _ box10100100 box10100101

theorem box1010011 : Box 73 73 672 32 := .top _ box10100110 box10100111

theorem box101001 : Box 73 73 640 64 := .low _ box1010010 box1010011

theorem box10100 : Box 0 146 640 64 := .top _ box101000 box101001

theorem box10101000 : Box 146 73 640 16 := .top _ box101010000 box101010001

theorem box10101001 : Box 146 73 656 16 := .top _ box101010010 box101010011

theorem box1010100 : Box 146 73 640 32 := .low _ box10101000 box10101001

theorem box1010101 : Box 146 73 672 32 := .top _ box10101010 box10101011

theorem box101010 : Box 146 73 640 64 := .low _ box1010100 box1010101

theorem box10101100 : Box 219 37 640 32 := .low _ box101011000 box101011001

theorem box1010110 : Box 219 74 640 32 := .top _ box10101100 box10101101

theorem box1010111 : Box 219 74 672 32 := .top _ box10101110 box10101111

theorem box101011 : Box 219 74 640 64 := .low _ box1010110 box1010111

theorem box10101 : Box 146 147 640 64 := .top _ box101010 box101011

theorem box1010 : Box 0 293 640 64 := .top _ box10100 box10101

theorem box101100 : Box 0 146 704 32 := .top _ box1011000 box1011001

theorem box101101 : Box 0 146 736 32 := .top _ box1011010 box1011011

theorem box10110 : Box 0 146 704 64 := .low _ box101100 box101101

theorem box101110 : Box 146 147 704 32 := .top _ box1011100 box1011101

theorem box101111 : Box 146 147 736 32 := .top _ box1011110 box1011111

theorem box10111 : Box 146 147 704 64 := .low _ box101110 box101111

theorem box1011 : Box 0 293 704 64 := .top _ box10110 box10111

theorem box101 : Box 0 293 640 128 := .low _ box1010 box1011

theorem box10 : Box 0 293 512 256 := .low _ box100 box101

theorem box1100000 : Box 0 73 768 32 := .top _ box11000000 box11000001

theorem box1100001 : Box 0 73 800 32 := .top _ box11000010 box11000011

theorem box110000 : Box 0 73 768 64 := .low _ box1100000 box1100001

theorem box1100011 : Box 73 73 800 32 := .top _ box11000110 box11000111

theorem box110001 : Box 73 73 768 64 := .low _ box1100010 box1100011

theorem box11000 : Box 0 146 768 64 := .top _ box110000 box110001

theorem box1100100 : Box 0 73 832 32 := .top _ box11001000 box11001001

theorem box110010 : Box 0 73 832 64 := .low _ box1100100 box1100101

theorem box110011 : Box 73 73 832 64 := .low _ box1100110 box1100111

theorem box11001 : Box 0 146 832 64 := .top _ box110010 box110011

theorem box1100 : Box 0 146 768 128 := .low _ box11000 box11001

theorem box110100 : Box 146 73 768 64 := .low _ box1101000 box1101001

theorem box110101 : Box 219 74 768 64 := .low _ box1101010 box1101011

theorem box11010 : Box 146 147 768 64 := .top _ box110100 box110101

theorem box110110 : Box 146 73 832 64 := .low _ box1101100 box1101101

theorem box110111 : Box 219 74 832 64 := .low _ box1101110 box1101111

theorem box11011 : Box 146 147 832 64 := .top _ box110110 box110111

theorem box1101 : Box 146 147 768 128 := .low _ box11010 box11011

theorem box110 : Box 0 293 768 128 := .top _ box1100 box1101

theorem box111000 : Box 0 73 896 64 := .low _ box1110000 box1110001

theorem box111001 : Box 73 73 896 64 := .low _ box1110010 box1110011

theorem box11100 : Box 0 146 896 64 := .top _ box111000 box111001

theorem box111010 : Box 0 73 960 64 := .low _ box1110100 box1110101

theorem box111011 : Box 73 73 960 64 := .low _ box1110110 box1110111

theorem box11101 : Box 0 146 960 64 := .top _ box111010 box111011

theorem box1110 : Box 0 146 896 128 := .low _ box11100 box11101

theorem box111100 : Box 146 73 896 64 := .low _ box1111000 box1111001

theorem box111101 : Box 219 74 896 64 := .low _ box1111010 box1111011

theorem box11110 : Box 146 147 896 64 := .top _ box111100 box111101

theorem box111110 : Box 146 73 960 64 := .low _ box1111100 box1111101

theorem box111111 : Box 219 74 960 64 := .low _ box1111110 box1111111

theorem box11111 : Box 146 147 960 64 := .top _ box111110 box111111

theorem box1111 : Box 146 147 896 128 := .low _ box11110 box11111

theorem box111 : Box 0 293 896 128 := .top _ box1110 box1111

theorem box11 : Box 0 293 768 256 := .low _ box110 box111

theorem box1 : Box 0 293 512 512 := .low _ box10 box11

theorem boxRoot : Box 0 293 0 1024 := .low _ box0 box1

theorem cover : Box 0 293 0 1024 := boxRoot

end EHP.Certificates.SepticFineStrips.SmallTop
