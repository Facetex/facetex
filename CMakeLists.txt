cmake_minimum_required(VERSION 3.16)
project(facetex VERSION 4.5.0 LANGUAGES C)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_C_EXTENSIONS ON)

option(FACETEX_SANITIZE "Enable AddressSanitizer and UndefinedBehaviorSanitizer for CI audits" OFF)
option(FACETEX_NATIVE_OPT "Enable -march=native for local builds (disable for portable wheels)" OFF)

find_path(GMP_INCLUDE_DIR NAMES gmp.h REQUIRED)
find_library(GMP_LIBRARY NAMES gmp libgmp REQUIRED)

add_library(facetex SHARED
    src/fx_core.c
    src/fx_plcp.c
    src/fx_lp.c
    src/fx_sparse.c
    src/fx_bounded.c
    src/fx_ilp.c
    src/fx_qp.c
    src/fx_socp.c
    src/fx_sdp.c
    src/fx_modp.c
)

target_include_directories(facetex PUBLIC include PRIVATE src ${GMP_INCLUDE_DIR})
target_compile_definitions(facetex PRIVATE FACETEX_BUILD_DLL)
target_compile_options(facetex PRIVATE -O3 -fno-math-errno -Wall -Wextra)

if(FACETEX_NATIVE_OPT)
    target_compile_options(facetex PRIVATE -march=native)
endif()

if(FACETEX_SANITIZE)
    target_compile_options(facetex PRIVATE -g -fsanitize=address,undefined)
    target_link_options(facetex PRIVATE -fsanitize=address,undefined)
endif()

# Always dynamically link GMP for LGPLv3 commercial-distribution compliance!
target_link_libraries(facetex PRIVATE ${GMP_LIBRARY} m)

set_target_properties(facetex PROPERTIES
    PREFIX "lib"
    OUTPUT_NAME "facetex"
)

if(WIN32)
    set_target_properties(facetex PROPERTIES SUFFIX ".dll")
endif()
