#include <cstdint>   // NOLINT(build/include_order)
#include <iostream>  // NOLINT(build/include_order)
#include <string>    // NOLINT(build/include_order)
inline bool in_range(int low, int x, int high) { return (low < x && x < high); }

int main(int argc, char** argv) {
  int a = 1;
  int b = 5;
  int c = 10;
  if ((a < b && b < c)) {
    std::cout << std::string{"b is between a and c"};
    std::cout << std::endl;
  }
  if (!((a < c && c < b))) {
    std::cout << std::string{"c is not between a and b"};
    std::cout << std::endl;
  }
  if ((a < b && b < c && c < 20)) {
    std::cout << std::string{"increasing"};
    std::cout << std::endl;
  }
  if ((c < b && b < a) || (a < b && b <= 5)) {
    std::cout << std::string{"either"};
    std::cout << std::endl;
  }
  if (in_range(1, 10, 10)) {
    std::cout << std::string{"10 is in range"};
    std::cout << std::endl;
  } else {
    std::cout << std::string{"10 is not in range"};
    std::cout << std::endl;
  }
  if (in_range(1, 5, 10)) {
    std::cout << std::string{"5 is in range"};
    std::cout << std::endl;
  }
  int i = 1;
  while ((a <= i && i < b)) {
    i += 1;
  }
  std::cout << i;
  std::cout << std::endl;
}
