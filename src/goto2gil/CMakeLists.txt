add_library(goto2gil gil.cpp print.cpp)

target_include_directories(goto2gil
    PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}
    PRIVATE ${CMAKE_CURRENT_BINARY_DIR}
)

target_link_libraries(goto2gil PUBLIC esbmc_common gotoprograms)
